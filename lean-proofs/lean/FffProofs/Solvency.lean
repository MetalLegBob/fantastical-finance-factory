/- Target 1 (staking is always solvent), as an invariant over every position, preserved by each
   live staking handler.

   The world: the stake pool, every position `users : ι → UserStake` (ι finite: all user_stake
   PDAs, including never-used ones, which Anchor creates zeroed), and the escrow balance. Owed =
   pending_rewards + Σ (rewards_earned + balance × (accumulator − checkpoint) / 10^18), computed
   exactly in ℚ (no flooring), so it is ≥ what the program will ever pay out. The invariant:
     Ckpt:    every checkpoint ≤ the accumulator,
     Books:   total_staked = D (dead stake) + Σ balances,
     Solvent: rent minimum + Owed ≤ escrow lamports.

   Proven on the machine-translated live handlers: claim, stake, unstake, update_cumulative.
   `deposit_rewards` is not translated; its step is shown abstractly (escrow +a and pending +a),
   which matches the live Tax helper `helpers/split.rs:54-96` by reading: it transfers
   `staking_portion` to the escrow PDA and then deposits exactly `staking_portion`, and
   deposit_rewards' seeds constraint pins that account to the escrow PDA.

   Assumptions (not modelled): Anchor's account constraints (each handler gets the right pool,
   the caller's own position, the real escrow PDA); only the staking program can debit the escrow
   PDA (anyone may add lamports, which only helps); the same rent minimum `m` throughout; the
   initialiser leaves pending = 0 and escrow ≥ m (`init_solvent`); the deployed program is built
   without the `test` feature (which adds `test_deposit_and_distribute`, `lib.rs:137`). -/
import FffProofs.Stake
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

/-- Exact effect of a successful live `update_rewards`: checkpoint moved to the accumulator,
    floor(balance × growth / 10^18) added to rewards_earned, balance and owner kept. -/
theorem update_rewards_ok_spec (pool : state.stake_pool.StakePool)
    (user u : state.user_stake.UserStake)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : helpers.math.update_rewards pool user = ok (.Ok (), u)) :
    user.rewards_per_token_paid.val ≤ pool.rewards_per_token_stored.val ∧
    u.rewards_per_token_paid = pool.rewards_per_token_stored ∧
    u.staked_balance = user.staked_balance ∧ u.owner = user.owner ∧
    u.rewards_earned.val = user.rewards_earned.val + user.staked_balance.val
      * (pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val) / P := by
  unfold helpers.math.update_rewards at h
  rcases h1 : U128.checked_sub pool.rewards_per_token_stored user.rewards_per_token_paid with _ | d
    <;> simp [h1, lift, from_residual_staking] at h
  rcases h2 : U128.checked_mul (UScalar.cast .U128 user.staked_balance) d with _ | m
    <;> simp [h2, from_residual_staking] at h
  rcases h3 : U128.checked_div m constants.PRECISION with _ | q
    <;> simp [h3, from_residual_staking] at h
  by_cases hq : q.val ≤ U64.max
  · simp [stk_try_from_eq_of_le q hq, core.result.Result.map_err] at h
    rcases h4 : U64.checked_add user.rewards_earned (UScalar.cast .U64 q) with _ | e
      <;> simp [h4, from_residual_staking] at h
    cases rc <;> simp [hclk, from_residual_same] at h
    obtain rfl := h
    obtain ⟨hle, hd⟩ := U128.checked_sub_some _ _ _ h1
    have hm := U128.checked_mul_some _ _ _ h2
    have hqv := U128.checked_div_some _ _ _ h3
    have he := U64.checked_add_some _ _ _ h4
    have hc : (UScalar.cast .U128 user.staked_balance).val = user.staked_balance.val :=
      U64.cast_U128_val_eq _
    refine ⟨hle, rfl, rfl, rfl, ?_⟩
    simp only
    rw [he, cast_U64_val_of_le q hq, hqv, hm, hc, hd, precision_val]
  · simp [stk_try_from_eq_of_gt q hq, core.result.Result.map_err,
      helpers.math.update_rewards.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,
      from_residual_same, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h

/-! ## Target 1: solvency as an invariant over all positions -/

abbrev UserStake := state.user_stake.UserStake

/-- What the program owes position `us` when the accumulator is `rpt`, computed exactly (no
    flooring): rewards_earned + balance × (rpt − checkpoint) / 10^18. -/
noncomputable def owedQ (rpt : Nat) (us : UserStake) : ℚ :=
  (us.rewards_earned.val : ℚ)
    + (us.staked_balance.val : ℚ) * ((rpt : ℚ) - us.rewards_per_token_paid.val) / P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Everything owed: pending (not yet finalised) plus every position's exact claim. -/
noncomputable def Owed (pool : Pool) (users : ι → UserStake) : ℚ :=
  (pool.pending_rewards.val : ℚ) + ∑ i, owedQ pool.rewards_per_token_stored.val (users i)

/-- Every checkpoint is at or below the accumulator. -/
def Ckpt (pool : Pool) (users : ι → UserStake) : Prop :=
  ∀ i, (users i).rewards_per_token_paid.val ≤ pool.rewards_per_token_stored.val

/-- total_staked = D (dead stake) + Σ balances. -/
def Books (D : Nat) (pool : Pool) (users : ι → UserStake) : Prop :=
  pool.total_staked.val = D + ∑ i, (users i).staked_balance.val

/-- Escrow covers the rent-exempt minimum `m` plus everything owed. -/
def Solvent (m escrow : Nat) (pool : Pool) (users : ι → UserStake) : Prop :=
  (m : ℚ) + Owed pool users ≤ escrow

theorem owedQ_add (r d : Nat) (us : UserStake) :
    owedQ (r + d) us = owedQ r us + (us.staked_balance.val : ℚ) * d / P := by
  unfold owedQ; push_cast; ring

/-- A successful `update_rewards` never raises what a position is owed, and afterwards the
    position is owed exactly its rewards_earned. -/
theorem update_rewards_owed (pool : Pool) (user u : UserStake)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : helpers.math.update_rewards pool user = ok (.Ok (), u)) :
    owedQ pool.rewards_per_token_stored.val u = u.rewards_earned.val ∧
    (u.rewards_earned.val : ℚ) ≤ owedQ pool.rewards_per_token_stored.val user := by
  obtain ⟨hle, hp, -, -, he⟩ := update_rewards_ok_spec pool user u rc hclk h
  refine ⟨by unfold owedQ; rw [hp]; simp, ?_⟩
  unfold owedQ
  rw [he]; push_cast
  have := Nat.cast_div_le (α := ℚ) (m := user.staked_balance.val
      * (pool.rewards_per_token_stored.val - user.rewards_per_token_paid.val)) (n := P)
  rw [Nat.cast_mul, Nat.cast_sub hle] at this
  linarith

theorem sum_update (g : UserStake → ℚ) (users : ι → UserStake) (j : ι) (x : UserStake) :
    ∑ i, g (Function.update users j x i) = ∑ i, g (users i) - g (users j) + g x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have : ∑ i ∈ Finset.univ.erase j, g (Function.update users j x i)
      = ∑ i ∈ Finset.univ.erase j, g (users i) :=
    Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [this]; ring

theorem sum_update_nat (g : UserStake → Nat) (users : ι → UserStake) (j : ι) (x : UserStake) :
    ∑ i, g (Function.update users j x i) + g (users j) = ∑ i, g (users i) + g x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have : ∑ i ∈ Finset.univ.erase j, g (Function.update users j x i)
      = ∑ i ∈ Finset.univ.erase j, g (users i) :=
    Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [this]; ring

/-- Target 1, `update_cumulative` step: finalising an epoch (either outcome) keeps the books,
    keeps every checkpoint ≤ the accumulator, and never raises what is owed. Uses target 3's
    argument: Σ balances ≤ total_staked, so the positions gain ≤ the pending it clears. -/
theorem finalise_preserves (old new : Pool) (epoch : U32) (users : ι → UserStake) (D : Nat)
    (hF : Finalised old new epoch) (hB : Books D old users) (hC : Ckpt old users) :
    Books D new users ∧ Ckpt new users ∧ Owed new users ≤ Owed old users := by
  obtain ⟨-, hp0, -, hT, -, -, -, hcase⟩ := hF
  have hB' : Books D new users := by unfold Books at *; rw [hT]; exact hB
  rcases hcase with ⟨-, hr, -⟩ | ⟨hp, hT0, hr, -⟩
  · refine ⟨hB', fun i => hr ▸ hC i, ?_⟩
    unfold Owed; rw [hr, hp0]; push_cast
    have := Nat.cast_nonneg (α := ℚ) old.pending_rewards.val
    linarith
  · refine ⟨hB', fun i => by rw [hr]; exact Nat.le_add_right_of_le (hC i), ?_⟩
    unfold Owed
    rw [hr, hp0]
    simp only [owedQ_add, Finset.sum_add_distrib]
    set d := old.pending_rewards.val * P / old.total_staked.val
    rw [← Finset.sum_div, ← Finset.sum_mul]
    push_cast
    -- Σ balances × d / P ≤ pending
    have hsum : (∑ i, ((users i).staked_balance.val : ℚ)) ≤ old.total_staked.val := by
      unfold Books at hB; rw [hB]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) D]
    have hd : (d : ℚ) ≤ (old.pending_rewards.val : ℚ) * P / old.total_staked.val := by
      have := Nat.cast_div_le (α := ℚ) (m := old.pending_rewards.val * P) (n := old.total_staked.val)
      push_cast at this; exact this
    have hTpos : (0 : ℚ) < old.total_staked.val := by exact_mod_cast Nat.pos_of_ne_zero hT0
    have hS0 : (0 : ℚ) ≤ ∑ i, ((users i).staked_balance.val : ℚ) :=
      Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    have key : (∑ i, ((users i).staked_balance.val : ℚ)) * d / P ≤ old.pending_rewards.val := by
      have hP : (0 : ℚ) < P := by norm_num [P]
      rw [div_le_iff₀ hP]
      calc (∑ i, ((users i).staked_balance.val : ℚ)) * d
          ≤ (∑ i, ((users i).staked_balance.val : ℚ))
              * ((old.pending_rewards.val : ℚ) * P / old.total_staked.val) :=
            mul_le_mul_of_nonneg_left hd hS0
        _ ≤ old.total_staked.val * ((old.pending_rewards.val : ℚ) * P / old.total_staked.val) :=
            mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = old.pending_rewards.val * P := by field_simp
    linarith

omit [Fintype ι] [DecidableEq ι] in
theorem owedQ_at_checkpoint (us : UserStake) (rpt : Nat)
    (hp : us.rewards_per_token_paid.val = rpt) : owedQ rpt us = us.rewards_earned.val := by
  unfold owedQ; rw [hp]; simp

omit [Fintype ι] [DecidableEq ι] in
theorem earned_le_owedQ (us : UserStake) (rpt : Nat) (hp : us.rewards_per_token_paid.val ≤ rpt) :
    (us.rewards_earned.val : ℚ) ≤ owedQ rpt us := by
  unfold owedQ
  have : (0 : ℚ) ≤ (us.staked_balance.val : ℚ) * ((rpt : ℚ) - us.rewards_per_token_paid.val) / P := by
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg (Nat.cast_nonneg _)
    have : ((us.rewards_per_token_paid.val : Nat) : ℚ) ≤ (rpt : ℚ) := by exact_mod_cast hp
    linarith
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem owedQ_zero (us : UserStake) (rpt : Nat) (hp : us.rewards_per_token_paid.val = rpt)
    (he : us.rewards_earned.val = 0) : owedQ rpt us = 0 := by
  simp [owedQ_at_checkpoint us rpt hp, he]

theorem Owed_update (pool : Pool) (users : ι → UserStake) (j : ι) (x : UserStake) :
    Owed pool (Function.update users j x)
      = Owed pool users - owedQ pool.rewards_per_token_stored.val (users j)
        + owedQ pool.rewards_per_token_stored.val x := by
  unfold Owed; rw [sum_update]; ring

omit [DecidableEq ι] in
theorem Owed_congr (pool pool' : Pool) (users : ι → UserStake)
    (hp : pool'.pending_rewards = pool.pending_rewards)
    (hr : pool'.rewards_per_token_stored = pool.rewards_per_token_stored) :
    Owed pool' users = Owed pool users := by
  unfold Owed; rw [hp, hr]

theorem Books_update (D : Nat) (pool pool' : Pool) (users : ι → UserStake) (j : ι) (x : UserStake)
    (hB : Books D pool users)
    (hT : pool'.total_staked.val + (users j).staked_balance.val
      = pool.total_staked.val + x.staked_balance.val) :
    Books D pool' (Function.update users j x) := by
  unfold Books at *
  have := sum_update_nat (fun us => us.staked_balance.val) users j x
  omega

theorem Ckpt_update (pool pool' : Pool) (users : ι → UserStake) (j : ι) (x : UserStake)
    (hC : Ckpt pool users)
    (hr : pool.rewards_per_token_stored.val ≤ pool'.rewards_per_token_stored.val)
    (hx : x.rewards_per_token_paid.val ≤ pool'.rewards_per_token_stored.val) :
    Ckpt pool' (Function.update users j x) := by
  intro i
  by_cases hi : i = j
  · subst hi; simp [hx]
  · rw [Function.update_of_ne hi]; exact le_trans (hC i) hr

/-- Target 1, `claim` step: the claimant's position becomes owed 0, escrow falls by exactly the
    amount paid, and that amount is ≤ what the position was owed; so the escrow still covers rent
    plus everything owed. Books and checkpoints are kept. -/
theorem claim_preserves (ctx ctx' : ClaimCtx) (users : ι → UserStake) (j : ι) (D : Nat)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (rent : anchor_lang.solana_program.rent.Rent)
    (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent))
    (mu : U64) (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok mu)
    (hj : users j = ctx.accounts.user_stake.data)
    (h : instructions.claim.handler ctx = ok (.Ok (), ctx'))
    (hC : Ckpt ctx.accounts.stake_pool.data users)
    (hB : Books D ctx.accounts.stake_pool.data users)
    (hS : Solvent mu.val ctx.accounts.escrow_vault.lamports.val ctx.accounts.stake_pool.data users) :
    Ckpt ctx'.accounts.stake_pool.data (Function.update users j ctx'.accounts.user_stake.data) ∧
    Books D ctx'.accounts.stake_pool.data (Function.update users j ctx'.accounts.user_stake.data) ∧
    Solvent mu.val ctx'.accounts.escrow_vault.lamports.val ctx'.accounts.stake_pool.data
      (Function.update users j ctx'.accounts.user_stake.data) := by
  obtain ⟨c, u, tc, ptc, -, hu, -, -, hav, he, -, -, -, hus, -, hps, -⟩ :=
    claim_ok_inv ctx ctx' rc hclk rent hrent mu hmin h
  obtain ⟨-, hpu, hbu, -, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
  obtain ⟨-, hle⟩ := update_rewards_owed _ _ _ rc hclk hu
  rw [← hj] at hle hbu
  have hx0 : owedQ ctx.accounts.stake_pool.data.rewards_per_token_stored.val
      ctx'.accounts.user_stake.data = 0 :=
    owedQ_zero _ _ (by rw [hus]; simp [hpu]) (by rw [hus]; simp)
  refine ⟨Ckpt_update _ _ _ _ _ hC (by rw [hps]) (by rw [hus, hps]; simp [hpu]),
    Books_update _ _ _ _ _ _ hB (by rw [hps, hus]; simp [hbu]), ?_⟩
  unfold Solvent at hS ⊢
  rw [Owed_congr ctx.accounts.stake_pool.data ctx'.accounts.stake_pool.data _ (by rw [hps]) (by rw [hps]),
    Owed_update, hx0, he,
    Nat.cast_sub (by omega)]
  linarith

/-- Target 1, `unstake` step: the position's up-to-date rewards move to pending_rewards and the
    position becomes owed 0, so nothing owed is created; escrow is untouched (the instruction
    moves no lamports). Books and checkpoints are kept. -/
theorem unstake_preserves (ctx ctx' : UnstakeCtx) (amount : U64) (users : ι → UserStake) (j : ι)
    (D m e : Nat)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (hj : users j = ctx.accounts.user_stake.data)
    (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx'))
    (hC : Ckpt ctx.accounts.stake_pool.data users)
    (hB : Books D ctx.accounts.stake_pool.data users)
    (hS : Solvent m e ctx.accounts.stake_pool.data users) :
    Ckpt ctx'.accounts.stake_pool.data (Function.update users j ctx'.accounts.user_stake.data) ∧
    Books D ctx'.accounts.stake_pool.data (Function.update users j ctx'.accounts.user_stake.data) ∧
    Solvent m e ctx'.accounts.stake_pool.data
      (Function.update users j ctx'.accounts.user_stake.data) := by
  obtain ⟨c, u, a1, -, -, -, -, -, -, -, hu, -, -, -, -, -, -, -, -, -, -, -, -, hp, ht, hr, he, hb,
    hpaid, -⟩ :=
    unstake_ok_inv ctx ctx' amount rc hclk h
  obtain ⟨-, hpu, -, -, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
  obtain ⟨-, hle⟩ := update_rewards_owed _ _ _ rc hclk hu
  rw [← hj] at hle hb
  have hx0 : owedQ ctx.accounts.stake_pool.data.rewards_per_token_stored.val
      ctx'.accounts.user_stake.data = 0 := owedQ_zero _ _ (by rw [hpaid, hpu]) he
  refine ⟨Ckpt_update _ _ _ _ _ hC (by rw [hr]) (by rw [hpaid, hpu, hr]),
    Books_update _ _ _ _ _ _ hB (by omega), ?_⟩
  unfold Solvent Owed at hS ⊢
  rw [sum_update, hr, hx0, hp]
  push_cast
  linarith

/-- Target 1, `stake` step: the position is brought up to date and its checkpoint moved to the
    accumulator before the balance grows, so what it is owed never rises (a new deposit earns
    nothing for past epochs); pending_rewards, the accumulator and escrow are untouched. Books and
    checkpoints are kept. -/
theorem stake_preserves (ctx ctx' : StakeCtx) (amount : U64) (users : ι → UserStake) (j : ι)
    (D m e : Nat)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (hj : users j = ctx.accounts.user_stake.data)
    (h : instructions.stake.handler ctx amount = ok (.Ok (), ctx'))
    (hC : Ckpt ctx.accounts.stake_pool.data users)
    (hB : Books D ctx.accounts.stake_pool.data users)
    (hS : Solvent m e ctx.accounts.stake_pool.data users) :
    Ckpt ctx'.accounts.stake_pool.data (Function.update users j ctx'.accounts.user_stake.data) ∧
    Books D ctx'.accounts.stake_pool.data (Function.update users j ctx'.accounts.user_stake.data) ∧
    Solvent m e ctx'.accounts.stake_pool.data
      (Function.update users j ctx'.accounts.user_stake.data) := by
  obtain ⟨c, v, u, -, -, -, -, b, t, -, -, hvb, hu, -, -, -, -, -, hps, ht, hus, hb, -, -, hvs⟩ :=
    stake_ok_inv ctx ctx' amount rc hclk h
  obtain ⟨-, hpu, -, -, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
  obtain ⟨-, hle⟩ := update_rewards_owed _ _ _ rc hclk hu
  have hx : owedQ ctx.accounts.stake_pool.data.rewards_per_token_stored.val
      ctx'.accounts.user_stake.data = u.rewards_earned.val := by
    rw [owedQ_at_checkpoint ctx'.accounts.user_stake.data _ (by rw [hus]; simp [hpu]), hus]
  have hv : owedQ ctx.accounts.stake_pool.data.rewards_per_token_stored.val v
      ≤ owedQ ctx.accounts.stake_pool.data.rewards_per_token_stored.val (users j) := by
    rcases hvs with rfl | ⟨hve, hvp⟩
    · rw [hj]
    · rw [owedQ_at_checkpoint _ _ (by rw [hvp]), hve, ← hj]
      exact earned_le_owedQ _ _ (hC j)
  refine ⟨Ckpt_update _ _ _ _ _ hC (by rw [hps]) (by rw [hus, hps]; simp [hpu]),
    Books_update _ _ _ _ _ _ hB (by rw [hps, hus]; simp only; rw [ht, hb, hj]; omega), ?_⟩
  unfold Solvent at hS ⊢
  rw [Owed_congr ctx.accounts.stake_pool.data ctx'.accounts.stake_pool.data _ (by rw [hps])
    (by rw [hps]), Owed_update, hx]
  linarith

/-- Target 1, `update_cumulative` step on the live handler: the positions are not touched, escrow
    is not touched, and (by `finalise_preserves`) books, checkpoints and solvency are kept. -/
theorem update_cumulative_preserves (ctx ctx' : Ctx) (epoch : U32) (users : ι → UserStake)
    (D m e : Nat)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx'))
    (hC : Ckpt ctx.accounts.stake_pool.data users)
    (hB : Books D ctx.accounts.stake_pool.data users)
    (hS : Solvent m e ctx.accounts.stake_pool.data users) :
    Ckpt ctx'.accounts.stake_pool.data users ∧ Books D ctx'.accounts.stake_pool.data users ∧
    Solvent m e ctx'.accounts.stake_pool.data users := by
  obtain ⟨hB', hC', hO⟩ := finalise_preserves _ _ epoch users D (handler_ok_inv ctx ctx' epoch rc hclk h)
    hB hC
  exact ⟨hC', hB', by unfold Solvent at *; linarith⟩

omit [DecidableEq ι] in
/-- Target 1, `deposit_rewards` step (not machine-translated; see the header): Tax first transfers
    `a` lamports into escrow, then the handler adds `a` to pending_rewards and changes nothing
    else that the invariant reads (positions, total_staked, accumulator). The whole invariant is
    kept. -/
theorem deposit_preserves (pool pool' : Pool) (users : ι → UserStake) (D m e a : Nat)
    (hp : pool'.pending_rewards.val = pool.pending_rewards.val + a)
    (hr : pool'.rewards_per_token_stored = pool.rewards_per_token_stored)
    (hT : pool'.total_staked = pool.total_staked)
    (hC : Ckpt pool users) (hB : Books D pool users) (hS : Solvent m e pool users) :
    Ckpt pool' users ∧ Books D pool' users ∧ Solvent m (e + a) pool' users := by
  refine ⟨fun i => hr ▸ hC i, by unfold Books at *; rw [hT]; exact hB, ?_⟩
  unfold Solvent Owed at *
  rw [hr, hp]; push_cast; linarith

omit [DecidableEq ι] in
/-- Base case: a fresh pool (nothing pending, total_staked = the dead stake D, every position
    zeroed as Anchor creates it) satisfies the whole invariant as soon as escrow holds the
    rent-exempt minimum. -/
theorem init_solvent (pool : Pool) (users : ι → UserStake) (D m e : Nat)
    (hp : pool.pending_rewards.val = 0) (hT : pool.total_staked.val = D)
    (hu : ∀ i, (users i).rewards_earned.val = 0 ∧ (users i).staked_balance.val = 0 ∧
      (users i).rewards_per_token_paid.val = 0)
    (he : m ≤ e) : Ckpt pool users ∧ Books D pool users ∧ Solvent m e pool users := by
  refine ⟨fun i => by rw [(hu i).2.2]; exact Nat.zero_le _, ?_, ?_⟩
  · unfold Books; rw [hT]; simp [hu]
  · unfold Solvent Owed owedQ
    rw [hp]
    simp [hu]
    exact_mod_cast he

omit [DecidableEq ι] in
/-- What target 1 buys: while the invariant holds, escrow minus the rent minimum covers every
    single position's exact claim. -/
theorem solvent_covers_each (pool : Pool) (users : ι → UserStake) (m e : Nat)
    (hC : Ckpt pool users) (hS : Solvent m e pool users) (j : ι) :
    (m : ℚ) + owedQ pool.rewards_per_token_stored.val (users j) ≤ e := by
  unfold Solvent Owed at hS
  have hnn : ∀ i ∈ Finset.univ, (0 : ℚ) ≤ owedQ pool.rewards_per_token_stored.val (users i) :=
    fun i _ => le_trans (Nat.cast_nonneg _) (earned_le_owedQ _ _ (hC i))
  have := Finset.single_le_sum hnn (Finset.mem_univ j)
  have := Nat.cast_nonneg (α := ℚ) pool.pending_rewards.val
  linarith

omit [DecidableEq ι] in
/-- Target 1, the payoff: while the invariant holds, the live `claim` can never fail for lack of
    escrow funds. The amount it would pay (rewards_earned brought up to date by the live
    `update_rewards`) plus the rent minimum is always ≤ escrow, which is exactly the check at
    `claim.rs:111`. -/
theorem claim_always_funded (pool : Pool) (users : ι → UserStake) (m e : Nat) (j : ι)
    (u : UserStake)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (hC : Ckpt pool users) (hS : Solvent m e pool users)
    (hu : helpers.math.update_rewards pool (users j) = ok (.Ok (), u)) :
    m + u.rewards_earned.val ≤ e := by
  have h1 := solvent_covers_each pool users m e hC hS j
  have h2 := (update_rewards_owed _ _ _ rc hclk hu).2
  have : ((m + u.rewards_earned.val : Nat) : ℚ) ≤ e := by push_cast; linarith
  exact_mod_cast this

end FffProofs.Staking