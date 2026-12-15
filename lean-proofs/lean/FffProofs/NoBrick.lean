/- Target 8 over ANY sequence of live staking instructions: no position can ever be bricked by
   the reward arithmetic.

   `update_rewards` (programs/staking/src/helpers/math.rs:43-89) runs first in claim, stake and
   unstake. It fails if balance × (accumulator − checkpoint) passes u128::MAX, or if
   rewards_earned + that / 10^18 passes u64::MAX. If either could happen, that position could
   never claim, stake or unstake again.

   New invariant `PosBound`: for every position,
       balance × (accumulator − checkpoint) ≤ total_distributed × 10^18.
   Every live step keeps it:
   - claim, stake and unstake set the touched position's checkpoint to the accumulator (its term
     becomes 0) and leave the accumulator and total_distributed alone;
   - update_cumulative grows the accumulator by floor(pending × 10^18 / total_staked) and
     total_distributed by pending; each balance is ≤ total_staked (Books), so each term grows by
     at most pending × 10^18;
   - deposit_rewards and outside steps do not touch either field or any position.

   total_distributed is a u64 field, so the product is ≤ u64::MAX × 10^18 < u128::MAX. The add
   is covered by solvency: rewards_earned + the new credit ≤ that position's exact claim ≤ escrow
   lamports ≤ u64::MAX (lamports are a u64).

   This also settles the "forfeited SOL is re-shared, so it counts again each time round"
   worry from the original target 8: every time round goes through total_distributed, which is a
   checked u64 add in update_cumulative. If that add would overflow, update_cumulative refuses
   (fails cleanly, nothing changes) and positions stay usable. -/
import FffProofs.Trace
import FffProofs.StakingTargets
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

section NoBrick
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every position's uncredited growth is at most total_distributed × 10^18. -/
def PosBound (pool : Pool) (users : ι → UserStake) : Prop :=
  ∀ i, (users i).staked_balance.val
      * (pool.rewards_per_token_stored.val - (users i).rewards_per_token_paid.val)
    ≤ pool.total_distributed.val * P

/-- A step that keeps the accumulator and total_distributed, and checkpoints position j to the
    accumulator, keeps PosBound. -/
theorem posbound_update (pool pool' : Pool) (users : ι → UserStake) (j : ι) (new : UserStake)
    (hr : pool'.rewards_per_token_stored = pool.rewards_per_token_stored)
    (hd : pool'.total_distributed = pool.total_distributed)
    (hn : new.rewards_per_token_paid = pool.rewards_per_token_stored)
    (hP : PosBound pool users) : PosBound pool' (Function.update users j new) := by
  intro i
  rw [hr, hd]
  by_cases hij : i = j
  · subst hij; rw [Function.update_self, hn]; simp
  · rw [Function.update_of_ne hij]; exact hP i

/-- Each balance is at most total_staked (Books). -/
theorem bal_le_total (D : Nat) (pool : Pool) (users : ι → UserStake)
    (hB : Books D pool users) (i : ι) :
    (users i).staked_balance.val ≤ pool.total_staked.val := by
  unfold Books at hB
  have := Finset.single_le_sum (f := fun i => (users i).staked_balance.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- update_cumulative keeps PosBound. -/
theorem update_cumulative_keeps_pos (ctx ctx' : Ctx) (epoch : U32) (users : ι → UserStake)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx'))
    (hC : Ckpt ctx.accounts.stake_pool.data users)
    (hB : Books constants.MINIMUM_STAKE.val ctx.accounts.stake_pool.data users)
    (hP : PosBound ctx.accounts.stake_pool.data users) :
    PosBound ctx'.accounts.stake_pool.data users := by
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := handler_ok_inv ctx ctx' epoch rc hclk h
  intro i
  rcases hc with ⟨-, he, hd⟩ | ⟨-, -, he, hd⟩
  · rw [he, hd]; exact hP i
  · rw [he, hd]
    have hb := bal_le_total _ _ _ hB i
    have hck := hC i
    have hstep := bal_mul_rpt_le _ ctx.accounts.stake_pool.data.pending_rewards.val _ hb
    unfold rpt at hstep
    have hi := hP i
    have hsplit : ctx.accounts.stake_pool.data.rewards_per_token_stored.val
        + ctx.accounts.stake_pool.data.pending_rewards.val * P
          / ctx.accounts.stake_pool.data.total_staked.val
        - (users i).rewards_per_token_paid.val
      = (ctx.accounts.stake_pool.data.rewards_per_token_stored.val
          - (users i).rewards_per_token_paid.val)
        + ctx.accounts.stake_pool.data.pending_rewards.val * P
          / ctx.accounts.stake_pool.data.total_staked.val := Nat.sub_add_comm hck
    rw [hsplit, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add hi hstep

/-- Every step keeps PosBound (given the Trace invariant SInv at the step's start). -/
theorem sstep_preserves_pos (m : Nat) (w w' : SWorld ι) (hs : SStep m w w') (hI : SInv m w)
    (hP : PosBound w.pool w.users) : PosBound w'.pool w'.users := by
  obtain ⟨hC, hB, -, -⟩ := hI
  cases hs with
  | claim ctx ctx' j rc rent mu hclk hrent hmin hm hpool hj he h =>
    rw [← hpool] at hP
    obtain ⟨_, u, _, _, -, hu, -, -, -, -, -, -, -, hus, -, hp, -⟩ :=
      claim_ok_inv ctx ctx' rc hclk rent hrent mu hmin h
    obtain ⟨-, hn, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
    exact posbound_update _ _ _ j _ (by rw [hp]) (by rw [hp]) (by rw [hus]; exact hn) hP
  | stake ctx ctx' amount j rc hclk hpool hj h =>
    rw [← hpool] at hP
    obtain ⟨_, _, u, _, _, _, _, _, _, -, -, -, hu, -, -, -, -, -, hp, -, hus, -⟩ :=
      stake_ok_inv ctx ctx' amount rc hclk h
    obtain ⟨-, hn, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
    exact posbound_update _ _ _ j _ (by rw [hp]) (by rw [hp]) (by rw [hus]; exact hn) hP
  | unstake ctx ctx' amount j rc hclk hpool hj h =>
    rw [← hpool] at hP
    obtain ⟨_, u, _, _, _, _, _, _, _, -, hu, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hn', -⟩ := unstake_ok_inv ctx ctx' amount rc hclk h
    obtain ⟨-, hn, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
    obtain ⟨hr, hd⟩ := unstake_keeps_acc_fields ctx ctx' amount rc hclk h
    exact posbound_update _ _ _ j _ hr hd (by rw [hn', hn]) hP
  | updateCumulative ctx ctx' epoch rc hclk hpool h =>
    rw [← hpool] at hC hB hP
    exact update_cumulative_keeps_pos ctx ctx' epoch w.users rc hclk h hC hB hP
  | deposit ctx ctx' amount rc hclk hpool h =>
    rw [← hpool] at hP
    obtain ⟨p, -, -, -, hp, -, -⟩ := deposit_ok_inv ctx ctx' amount rc hclk h
    intro i; rw [hp]; exact hP i
  | outside e' he => exact hP

/-- Both invariants hold after any run. -/
theorem sinv_pos_forever (m : Nat) (w w' : SWorld ι)
    (hrun : Relation.ReflTransGen (SStep m) w w')
    (h0 : SInv m w) (hP0 : PosBound w.pool w.users) :
    SInv m w' ∧ PosBound w'.pool w'.users := by
  induction hrun with
  | refl => exact ⟨h0, hP0⟩
  | tail hs' hs ih =>
    exact ⟨sstep_preserves m _ _ hs ih.1, sstep_preserves_pos m _ _ hs ih.1 ih.2⟩

/-- A freshly initialised pool (all-zero positions) satisfies PosBound. -/
theorem posbound_zero (pool : Pool) (users : ι → UserStake)
    (hu : ∀ i, (users i).staked_balance.val = 0) : PosBound pool users := by
  intro i; rw [hu i]; simp

/-- **Target 8 over any run.** From a fresh pool, in every reachable state and for every
    position, the live `update_rewards` succeeds and credits exactly
    floor(balance × (accumulator − checkpoint) / 10^18). So no sequence of instructions, by
    anyone, can leave a position unable to claim, stake or unstake because of reward
    arithmetic. The only extra premise is that the escrow's lamports fit in a u64, which every
    Solana account balance does. -/
theorem update_rewards_never_bricks (m : Nat) (w0 w : SWorld ι)
    (hrun : Relation.ReflTransGen (SStep m) w0 w)
    (h0 : SInv m w0) (hP0 : PosBound w0.pool w0.users)
    (hesc : w.escrow ≤ U64.max)
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) (j : ι) :
    ∃ e : U64,
      helpers.math.update_rewards w.pool (w.users j) =
        ok (.Ok (), { w.users j with rewards_per_token_paid := w.pool.rewards_per_token_stored,
                                     rewards_earned := e, last_update_slot := c.slot }) ∧
      e.val = (w.users j).rewards_earned.val + (w.users j).staked_balance.val
        * (w.pool.rewards_per_token_stored.val - (w.users j).rewards_per_token_paid.val) / P := by
  obtain ⟨⟨hC, -, hS, -⟩, hP⟩ := sinv_pos_forever m w0 w hrun h0 hP0
  apply update_rewards_spec _ _ c hclk (hC j)
  · -- the product: ≤ total_distributed × 10^18 ≤ u64::MAX × 10^18 < u128::MAX
    have h1 := hP j
    have h2 : w.pool.total_distributed.val ≤ 18446744073709551615 := by
      have := w.pool.total_distributed.hBounds; simp at this; omega
    rw [U128.max_eq]
    have := Nat.mul_le_mul_right P h2
    simp only [P] at *
    omega
  · -- the add: ≤ this position's exact claim ≤ escrow ≤ u64::MAX
    have hcov := solvent_covers_each _ _ _ _ hC hS j
    unfold owedQ at hcov
    set us := w.users j
    have hq : us.rewards_per_token_paid.val ≤ w.pool.rewards_per_token_stored.val := hC j
    have hcast : ((w.pool.rewards_per_token_stored.val - us.rewards_per_token_paid.val : Nat) : ℚ)
        = (w.pool.rewards_per_token_stored.val : ℚ) - us.rewards_per_token_paid.val := by
      push_cast [Nat.cast_sub hq]; ring
    have hfl : ((us.staked_balance.val
        * (w.pool.rewards_per_token_stored.val - us.rewards_per_token_paid.val) / P : Nat) : ℚ)
        ≤ (us.staked_balance.val : ℚ)
          * ((w.pool.rewards_per_token_stored.val : ℚ) - us.rewards_per_token_paid.val) / P := by
      rw [← hcast]
      exact_mod_cast Nat.cast_div_le
    have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg _
    have hE : (w.escrow : ℚ) ≤ (U64.max : Nat) := by exact_mod_cast hesc
    have : ((us.rewards_earned.val + us.staked_balance.val
        * (w.pool.rewards_per_token_stored.val - us.rewards_per_token_paid.val) / P : Nat) : ℚ)
        ≤ (U64.max : Nat) := by
      push_cast
      push_cast at hfl
      linarith
    exact_mod_cast this

end NoBrick

/-! ## Non-vacuity: the live init + stake run satisfies every hypothesis -/
section Witnesses
open FffProofs.Staking.Witness

theorem nobrick_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctxs : _, instructions.stake.handler stakeCtx 5#u64 = ok (.Ok (), ctxs) ∧
      SInv 0 (⟨pool0, fun _ : Unit => user0, 0⟩ : SWorld Unit) ∧
      PosBound pool0 (fun _ : Unit => user0) ∧
      Relation.ReflTransGen (SStep 0) (⟨pool0, fun _ : Unit => user0, 0⟩ : SWorld Unit)
        ⟨ctxs.accounts.stake_pool.data, Function.update (fun _ : Unit => user0) ()
          ctxs.accounts.user_stake.data, 0⟩ := by
  obtain ⟨ctxi, ctxs, -, -, hI, hs, hstep⟩ := trace_not_vacuous c hclk hcpi
  exact ⟨ctxs, hs, hI, posbound_zero _ _ (fun _ => by simp [user0]),
    Relation.ReflTransGen.single hstep⟩

end Witnesses

end FffProofs.Staking
