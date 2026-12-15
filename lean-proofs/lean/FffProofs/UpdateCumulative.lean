/- Handler-level proofs on the LIVE `update_cumulative` instruction
   (programs/staking/src/instructions/update_cumulative.rs, 09fa2c6fc, byte-identical, pinned).
   The handler body is machine-translated by Aeneas; only `Clock::get` and Anchor's `Account`
   deref/deref_mut come from the stand-in (gap S2-S4, docs/gap-report.md).

   Anchor's account constraints (Epoch-PDA signer, pool seeds, `initialized`) run before the
   handler and are NOT modelled; these theorems are about the handler body only. When a
   handler returns `Err`, Solana discards every write, so only the `Ok` outcomes change state. -/
import FffProofs.StakingTargets
open Aeneas Aeneas.Std Result fff_staking

namespace FffProofs.Staking

/-- What the handler leaves in the pool when it returns `Ok`. -/
abbrev Pool := state.stake_pool.StakePool
abbrev Ctx := anchor_lang.Context instructions.update_cumulative.UpdateCumulative
  instructions.update_cumulative.UpdateCumulativeBumps

@[simp] theorem deref_eq {T : Type} (a : anchor_lang.Account T) :
    anchor_lang.Account.Insts.CoreOpsDerefDeref.deref a = ok a.data := rfl

@[simp] theorem deref_mut_eq {T : Type} (a : anchor_lang.Account T) :
    anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut a
      = ok (a.data, fun d => { a with data := d }) := rfl

/-- (a) Double-update guard: an epoch number that is not strictly newer is refused. -/
theorem handler_rejects_stale_epoch (ctx : Ctx) (epoch : U32) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hstale : epoch.val ≤ ctx.accounts.stake_pool.data.last_update_epoch.val) :
    ∃ e ctx', instructions.update_cumulative.handler ctx epoch = ok (.Err e, ctx') := by
  have h : ¬ ctx.accounts.stake_pool.data.last_update_epoch.val < epoch.val := by omega
  unfold instructions.update_cumulative.handler
  simp [hclk, h, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from]

/-- (b) Nothing to distribute, or nobody staked: `pending_rewards` is set to 0 and the epoch is
    recorded; the accumulator and `total_distributed` do not change.
    NOTE: when `total_staked = 0` and `pending_rewards > 0` the pending SOL is cleared without
    being credited to anyone (it stays in escrow, owed to no one). The 1-MOTION dead stake
    (`initialize_stake_pool.rs:149-162`) is what keeps `total_staked > 0` on mainnet; see
    `handler_distribute`. -/
theorem handler_skip (ctx : Ctx) (epoch : U32) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hnew : ctx.accounts.stake_pool.data.last_update_epoch.val < epoch.val)
    (hnone : ctx.accounts.stake_pool.data.pending_rewards.val = 0
             ∨ ctx.accounts.stake_pool.data.total_staked.val = 0) :
    ∃ ctx', instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx') ∧
      ctx'.accounts.stake_pool.data =
        { ctx.accounts.stake_pool.data with pending_rewards := 0#u64,
                                            last_update_epoch := epoch } := by
  unfold instructions.update_cumulative.handler
  rcases hnone with hp | hT
  · simp [hclk, hnew, hp]
  · by_cases hp : 0 < ctx.accounts.stake_pool.data.pending_rewards.val <;> simp [hclk, hnew, hp, hT]

/-- (c) The distribution step, exactly: if there is something to distribute, someone staked, and
    both adds fit, the handler returns `Ok` and the pool afterwards is the pool before with
    accumulator += floor(pending × 10^18 / total_staked), total_distributed += pending,
    pending = 0, last_update_epoch = epoch. Nothing else changes (total_staked, total_claimed,
    initialized, bump are untouched). The `pending × 10^18` product can never overflow and the
    division can never hit zero, so the only possible `Overflow` errors are the two adds. -/
theorem handler_distribute (ctx : Ctx) (epoch : U32) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hnew : ctx.accounts.stake_pool.data.last_update_epoch.val < epoch.val)
    (hp : ctx.accounts.stake_pool.data.pending_rewards.val ≠ 0)
    (hT : ctx.accounts.stake_pool.data.total_staked.val ≠ 0)
    (hS : ctx.accounts.stake_pool.data.rewards_per_token_stored.val
            + ctx.accounts.stake_pool.data.pending_rewards.val * P
              / ctx.accounts.stake_pool.data.total_staked.val ≤ U128.max)
    (hD : ctx.accounts.stake_pool.data.total_distributed.val
            + ctx.accounts.stake_pool.data.pending_rewards.val ≤ U64.max) :
    ∃ ctx' : Ctx, ∃ s : U128, ∃ d : U64,
      instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx') ∧
      ctx'.accounts.stake_pool.data =
        { ctx.accounts.stake_pool.data with
            rewards_per_token_stored := s, total_distributed := d,
            pending_rewards := 0#u64, last_update_epoch := epoch } ∧
      s.val = ctx.accounts.stake_pool.data.rewards_per_token_stored.val
              + ctx.accounts.stake_pool.data.pending_rewards.val * P
                / ctx.accounts.stake_pool.data.total_staked.val ∧
      d.val = ctx.accounts.stake_pool.data.total_distributed.val
              + ctx.accounts.stake_pool.data.pending_rewards.val := by
  generalize hpool : ctx.accounts.stake_pool.data = pool at *
  have hp' : 0 < pool.pending_rewards.val := by omega
  have hT' : 0 < pool.total_staked.val := by omega
  have hPv := u64_le pool.pending_rewards
  have hPc : (UScalar.cast .U128 pool.pending_rewards).val = pool.pending_rewards.val :=
    U64.cast_U128_val_eq _
  have hTc : (UScalar.cast .U128 pool.total_staked).val = pool.total_staked.val :=
    U64.cast_U128_val_eq _
  obtain ⟨m, hm, hmv⟩ := U128.checked_mul_of_le (UScalar.cast .U128 pool.pending_rewards)
    constants.PRECISION (by rw [hPc, precision_val, U128.max_eq]; simp only [P]; omega)
  obtain ⟨q, hq, hqv⟩ := U128.checked_div_of_ne m (UScalar.cast .U128 pool.total_staked)
    (by rw [hTc]; exact hT)
  have hqv' : q.val = pool.pending_rewards.val * P / pool.total_staked.val := by
    rw [hqv, hmv, hPc, precision_val, hTc]
  obtain ⟨s, hs, hsv⟩ := U128.checked_add_of_le pool.rewards_per_token_stored q
    (by rw [hqv']; exact hS)
  obtain ⟨d, hd, hdv⟩ := U64.checked_add_of_le pool.total_distributed pool.pending_rewards hD
  unfold instructions.update_cumulative.handler
  simp [hpool, hclk, hnew, hp', hT', lift, hm, hq, hs, hd]
  exact ⟨by rw [hsv, hqv'], hdv⟩

/-! ## Every successful run (whatever the clock returns) -/

/-- The new pool state after an `Ok` run, as a formula on the old one. -/
def Finalised (old new : Pool) (epoch : U32) : Prop :=
  old.last_update_epoch.val < epoch.val ∧
  new.pending_rewards.val = 0 ∧ new.last_update_epoch = epoch ∧
  new.total_staked = old.total_staked ∧ new.total_claimed = old.total_claimed ∧
  new.initialized = old.initialized ∧ new.bump = old.bump ∧
  ( ((old.pending_rewards.val = 0 ∨ old.total_staked.val = 0) ∧
      new.rewards_per_token_stored = old.rewards_per_token_stored ∧
      new.total_distributed = old.total_distributed)
  ∨ (old.pending_rewards.val ≠ 0 ∧ old.total_staked.val ≠ 0 ∧
      new.rewards_per_token_stored.val = old.rewards_per_token_stored.val
        + old.pending_rewards.val * P / old.total_staked.val ∧
      new.total_distributed.val = old.total_distributed.val + old.pending_rewards.val) )

/-- (d) Inversion: whenever the live handler returns `Ok`, the pool it leaves is exactly one of
    the two outcomes above. There is no other way to succeed. -/
theorem handler_ok_inv (ctx ctx' : Ctx) (epoch : U32)
    (r : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok r)
    (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx')) :
    Finalised ctx.accounts.stake_pool.data ctx'.accounts.stake_pool.data epoch := by
  unfold instructions.update_cumulative.handler at h
  cases r with
  | Err e => simp [hclk, from_residual_same] at h
  | Ok c =>
    simp [hclk, lift, anchor_lang.error.Error.Insts.CoreConvertFromStakingError.from] at h
    split_ifs at h with h1 h2 h3
    · rcases hm : U128.checked_mul (UScalar.cast .U128 ctx.accounts.stake_pool.data.pending_rewards)
          constants.PRECISION with _ | m <;> simp [hm] at h
      rcases hq : m.checked_div (UScalar.cast .U128 ctx.accounts.stake_pool.data.total_staked)
          with _ | q <;> simp [hq] at h
      rcases hs : ctx.accounts.stake_pool.data.rewards_per_token_stored.checked_add q
          with _ | s <;> simp [hs] at h
      rcases hd : ctx.accounts.stake_pool.data.total_distributed.checked_add
          ctx.accounts.stake_pool.data.pending_rewards with _ | d <;> simp [hd] at h
      subst h
      have hmv := U128.checked_mul_some _ _ _ hm
      have hqv := U128.checked_div_some _ _ _ hq
      have hsv := U128.checked_add_some _ _ _ hs
      have hdv := U64.checked_add_some _ _ _ hd
      rw [U64.cast_U128_val_eq, precision_val] at hmv
      rw [U64.cast_U128_val_eq, hmv] at hqv
      refine ⟨h1, by simp, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨by omega, by omega, ?_, hdv⟩⟩
      rw [hsv, hqv]
    · simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h; subst h
      exact ⟨h1, by simp, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨Or.inr (by omega), rfl, rfl⟩⟩
    · simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at h; subst h
      exact ⟨h1, by simp, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨Or.inl (by omega), rfl, rfl⟩⟩
    · simp at h

/-! ## Target 9: the accumulator only grows, and its add has ~18 million epochs of headroom -/

/-- Target 9 (part 1). Every successful `update_cumulative` leaves the reward accumulator
    greater than or equal to what it was. -/
theorem accumulator_never_decreases (ctx ctx' : Ctx) (epoch : U32)
    (r : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok r)
    (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx')) :
    ctx.accounts.stake_pool.data.rewards_per_token_stored.val
      ≤ ctx'.accounts.stake_pool.data.rewards_per_token_stored.val := by
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := handler_ok_inv ctx ctx' epoch r hclk h
  rcases hc with ⟨-, he, -⟩ | ⟨-, -, he, -⟩
  · rw [he]
  · rw [he]; exact Nat.le_add_right _ _

/-- MINIMUM_STAKE (programs/staking/src/constants.rs:32): 1 MOTION = 10^6 base units. -/
abbrev MinStake : Nat := 1000000

/-- The most one epoch can add to the accumulator while `total_staked ≥ 1 MOTION`. -/
abbrev MaxStep : Nat := 18446744073709551615 * 1000000000000

theorem step_le (p T : Nat) (hp : p ≤ U64.max) (hT : MinStake ≤ T) : p * P / T ≤ MaxStep := by
  rw [U64.max_eq] at hp
  apply Nat.div_le_of_le_mul
  calc p * P ≤ 18446744073709551615 * P := Nat.mul_le_mul_right _ hp
    _ = MinStake * MaxStep := by norm_num
    _ ≤ T * MaxStep := Nat.mul_le_mul_right _ hT

/-- Target 9 (part 2). While `total_staked ≥ 1 MOTION`, the accumulator add cannot overflow
    for at least 18,446,743 epoch finalisations starting from 0, even if every one of them
    distributes u64::MAX lamports (≈ 18.4 billion SOL). With the shortest allowed epoch
    (MIN_EPOCH_LENGTH_SLOTS = 150, ≈ 1 min) that is over 34 years. Stated as: after n successful
    finalisations each with total_staked ≥ 1 MOTION, accumulator ≤ n × MaxStep; and while
    n < 18,446,744 the next add fits in a u128. -/
theorem accumulator_bound (a p T n : Nat) (ha : a ≤ n * MaxStep) (hp : p ≤ U64.max)
    (hT : MinStake ≤ T) : a + p * P / T ≤ (n + 1) * MaxStep := by
  calc a + p * P / T ≤ n * MaxStep + MaxStep := Nat.add_le_add ha (step_le p T hp hT)
    _ = (n + 1) * MaxStep := (Nat.succ_mul n MaxStep).symm

theorem accumulator_add_fits (a p T n : Nat) (ha : a ≤ n * MaxStep) (hn : n < 18446744)
    (hp : p ≤ U64.max) (hT : MinStake ≤ T) : a + p * P / T ≤ U128.max := by
  have h1 := accumulator_bound a p T n ha hp hT
  have h2 : (n + 1) * MaxStep ≤ 18446744 * MaxStep := Nat.mul_le_mul_right _ (by omega)
  rw [U128.max_eq]; simp only [MaxStep] at h1 h2 ⊢; omega

/-! ## Target 3 on the live handler -/

/-- Target 3. Take any successful `update_cumulative` and any set of positions whose balances add
    up to at most `total_staked` (on-chain: total_staked = 1 MOTION dead stake + Σ staked
    balances). Crediting every position its floor(balance × Δaccumulator / 10^18) pays out at most
    the `pending_rewards` that the handler cleared. The dead stake's share and the flooring dust
    stay in escrow. -/
theorem finalise_never_overpays (ctx ctx' : Ctx) (epoch : U32)
    (r : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok r)
    (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx'))
    (bs : List Nat) (hbs : bs.sum ≤ ctx.accounts.stake_pool.data.total_staked.val) :
    (bs.map (fun b => b * (ctx'.accounts.stake_pool.data.rewards_per_token_stored.val
                          - ctx.accounts.stake_pool.data.rewards_per_token_stored.val) / P)).sum
      ≤ ctx.accounts.stake_pool.data.pending_rewards.val := by
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := handler_ok_inv ctx ctx' epoch r hclk h
  rcases hc with ⟨-, he, -⟩ | ⟨-, -, he, -⟩
  · rw [he]; simp
  · have hd : ctx'.accounts.stake_pool.data.rewards_per_token_stored.val
        - ctx.accounts.stake_pool.data.rewards_per_token_stored.val
        = rpt ctx.accounts.stake_pool.data.pending_rewards.val
              ctx.accounts.stake_pool.data.total_staked.val := by
      rw [he, rpt]; exact Nat.add_sub_cancel_left _ _
    rw [hd]; exact epoch_payout_le_deposit _ _ bs hbs

end FffProofs.Staking
