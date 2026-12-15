/- Target 5 over ANY sequence of live staking instructions: a position's lifetime credit is at
   most its exact pro-rata share of everything finalised while it held a balance.

   Two ghost counters per position ride along with the staking world (`SWorld` from Trace.lean):
   - `credited i`: every lamport `update_rewards` ever credited to position i. That is everything
     it was ever paid by claim, plus everything it forfeited on unstake, plus what it holds now.
   - `share i`: Σ over every successful `update_cumulative`, of
       (i's balance at that moment) × (pending finalised) / total_staked,
     computed exactly in ℚ. While i has no balance its term is 0, so this is i's pro-rata
     share of the deposits finalised while it was staked.

   A ghost step (`GStep`) is a real step (`SStep`) plus the ghost update. Its labels are tied to
   the real step by hypotheses: a "user" step must be one whose `update_rewards` result is `u`,
   touches only position j and checkpoints j; a "cumul" step must be a successful
   `update_cumulative` (Finalised); anything else leaves positions and the accumulator alone.
   `sstep_lifts` proves every real step has such a ghost step, so the ghost counters can follow
   any real run.

   Invariant `GInv`: credited i + balance_i × (accumulator − checkpoint_i) / 10^18 ≤ share i.
   So credited i ≤ share i at every point of every run (`lifetime_credit_le_share`).

   "No position is paid twice for the same epoch" is the same statement read the other way:
   every credit is charged against share i, which grows only by i's own pro-rata slice of each
   finalised epoch. -/
import FffProofs.NoBrick
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

section Lifetime
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The staking world plus the two ghost counters. -/
structure GWorld (ι : Type) where
  w : SWorld ι
  share : ι → ℚ
  credited : ι → Nat

/-- A real step plus its ghost update. -/
inductive GStep (m : Nat) : GWorld ι → GWorld ι → Prop
  /-- claim, stake or unstake on position j: credited j grows by exactly what `update_rewards`
      credited. It runs on `v`: the stored position, or (stake's first-time branch) the same
      balance and earned with the checkpoint reset to the accumulator, which credits 0. -/
  | user (g : GWorld ι) (w' : SWorld ι) (j : ι) (v u : UserStake)
      (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hs : SStep m g.w w')
      (hvb : v.staked_balance = (g.w.users j).staked_balance)
      (hve : v.rewards_earned = (g.w.users j).rewards_earned)
      (hvp : v.rewards_per_token_paid = (g.w.users j).rewards_per_token_paid ∨
        v.rewards_per_token_paid = g.w.pool.rewards_per_token_stored)
      (hu : helpers.math.update_rewards g.w.pool v = ok (.Ok (), u))
      (hw : ∀ i, i ≠ j → w'.users i = g.w.users i)
      (hr : w'.pool.rewards_per_token_stored = g.w.pool.rewards_per_token_stored)
      (hp : (w'.users j).rewards_per_token_paid = g.w.pool.rewards_per_token_stored) :
      GStep m g ⟨w', g.share, Function.update g.credited j
        (g.credited j + (u.rewards_earned.val - (g.w.users j).rewards_earned.val))⟩
  /-- a successful update_cumulative: each position's share grows by its exact pro-rata slice. -/
  | cumul (g : GWorld ι) (w' : SWorld ι) (epoch : U32)
      (hs : SStep m g.w w') (hw : w'.users = g.w.users) (hf : Finalised g.w.pool w'.pool epoch) :
      GStep m g ⟨w', fun i => g.share i + ((g.w.users i).staked_balance.val : ℚ)
        * g.w.pool.pending_rewards.val / g.w.pool.total_staked.val, g.credited⟩
  /-- deposit_rewards and outside steps: positions and the accumulator are untouched. -/
  | other (g : GWorld ι) (w' : SWorld ι)
      (hs : SStep m g.w w') (hw : w'.users = g.w.users)
      (hr : w'.pool.rewards_per_token_stored = g.w.pool.rewards_per_token_stored) :
      GStep m g ⟨w', g.share, g.credited⟩

theorem gstep_sstep (m : Nat) (g g' : GWorld ι) (h : GStep m g g') : SStep m g.w g'.w := by
  cases h with
  | user _ _ _ _ _ _ hs => exact hs
  | cumul _ _ hs => exact hs
  | other _ hs => exact hs

/-- Every real step can be followed by the ghost counters. -/
theorem sstep_lifts (m : Nat) (w w' : SWorld ι) (share : ι → ℚ) (credited : ι → Nat)
    (hs : SStep m w w') : ∃ g', GStep m ⟨w, share, credited⟩ g' ∧ g'.w = w' := by
  have hs0 := hs
  cases hs with
  | claim ctx ctx' j rc rent mu hclk hrent hmin hm hpool hj he h =>
    obtain ⟨_, u, _, _, -, hu, -, -, -, -, -, -, -, hus, -, hp, -⟩ :=
      claim_ok_inv ctx ctx' rc hclk rent hrent mu hmin h
    obtain ⟨-, hn, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
    rw [hpool, ← hj] at hu
    refine ⟨_, GStep.user _ _ j _ u rc hclk hs0 rfl rfl (Or.inl rfl) hu
      (fun i hi => Function.update_of_ne hi _ _)
      (by simp only; rw [hp, hpool]) (by simp only [Function.update_self]; rw [hus, hn, hpool]),
      rfl⟩
  | stake ctx ctx' amount j rc hclk hpool hj h =>
    obtain ⟨_, v, u, _, _, _, _, _, _, -, -, hvb, hu, -, -, -, -, -, hp, -, hus, -, -, -, hv⟩ :=
      stake_ok_inv ctx ctx' amount rc hclk h
    obtain ⟨-, hn, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
    rw [hpool] at hu hv; rw [← hj] at hvb hv
    have hv' : v.rewards_earned = (w.users j).rewards_earned ∧
        (v.rewards_per_token_paid = (w.users j).rewards_per_token_paid ∨
         v.rewards_per_token_paid = w.pool.rewards_per_token_stored) := by
      rcases hv with hv | ⟨hve, hvp⟩
      · rw [hv]; exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨hve, Or.inr hvp⟩
    obtain ⟨hve, hvp⟩ := hv'
    have hr : ctx'.accounts.stake_pool.data.rewards_per_token_stored
        = w.pool.rewards_per_token_stored := by rw [hp, hpool]
    have hpd : ctx'.accounts.user_stake.data.rewards_per_token_paid
        = w.pool.rewards_per_token_stored := by rw [hus, ← hpool]; exact hn
    exact ⟨_, GStep.user _ _ j v u rc hclk hs0 hvb hve hvp hu
      (fun i hi => Function.update_of_ne hi _ _) hr
      (by simp only [Function.update_self]; exact hpd), rfl⟩
  | unstake ctx ctx' amount j rc hclk hpool hj h =>
    obtain ⟨_, u, _, _, _, _, _, _, _, -, hu, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hn', -⟩ := unstake_ok_inv ctx ctx' amount rc hclk h
    obtain ⟨-, hn, -⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
    obtain ⟨hr, -⟩ := unstake_keeps_acc_fields ctx ctx' amount rc hclk h
    rw [hpool, ← hj] at hu
    refine ⟨_, GStep.user _ _ j _ u rc hclk hs0 rfl rfl (Or.inl rfl) hu
      (fun i hi => Function.update_of_ne hi _ _)
      (by simp only; rw [hr, hpool]) (by simp only [Function.update_self]; rw [hn', hn, hpool]),
      rfl⟩
  | updateCumulative ctx ctx' epoch rc hclk hpool h =>
    have hf := handler_ok_inv ctx ctx' epoch rc hclk h
    rw [hpool] at hf
    exact ⟨_, GStep.cumul _ _ epoch hs0 rfl hf, rfl⟩
  | deposit ctx ctx' amount rc hclk hpool h =>
    obtain ⟨p, -, -, -, hp, -, -⟩ := deposit_ok_inv ctx ctx' amount rc hclk h
    exact ⟨_, GStep.other _ _ hs0 rfl (by simp only; rw [hp, hpool]), rfl⟩
  | outside e' he => exact ⟨_, GStep.other _ _ hs0 rfl rfl, rfl⟩

/-- Lifetime credit plus what is still uncredited never exceeds the pro-rata share. -/
def GInv (g : GWorld ι) : Prop :=
  ∀ i, (g.credited i : ℚ) + ((g.w.users i).staked_balance.val : ℚ)
      * ((g.w.pool.rewards_per_token_stored.val : ℚ) - (g.w.users i).rewards_per_token_paid.val) / P
    ≤ g.share i

theorem uncredited_nonneg (b r q : Nat) (h : q ≤ r) :
    (0 : ℚ) ≤ (b : ℚ) * ((r : ℚ) - q) / P := by
  have : (q : ℚ) ≤ r := by exact_mod_cast h
  apply div_nonneg _ (by norm_num)
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

/-- Every ghost step keeps GInv (given SInv at its start). -/
theorem gstep_preserves_ginv (m : Nat) (g g' : GWorld ι) (hs : GStep m g g') (hI : SInv m g.w)
    (hG : GInv g) : GInv g' := by
  obtain ⟨hC, -, -, -⟩ := hI
  cases hs with
  | user w' j v u rc hclk hs hvb hve hvp hu hw hr hp =>
    obtain ⟨hvq, -, -, -, he⟩ := update_rewards_ok_spec _ _ _ rc hclk hu
    -- the credit is floor(balance × (accumulator − v's checkpoint) / 10^18) ≤ the exact
    -- uncredited amount of the stored position
    have hcr : ((u.rewards_earned.val - (g.w.users j).rewards_earned.val : Nat) : ℚ)
        ≤ ((g.w.users j).staked_balance.val : ℚ) * ((g.w.pool.rewards_per_token_stored.val : ℚ)
          - (g.w.users j).rewards_per_token_paid.val) / P := by
      rw [he, hve, hvb, Nat.add_sub_cancel_left]
      rcases hvp with hq | hq
      · rw [hq] at hvq ⊢
        have hcast : ((g.w.pool.rewards_per_token_stored.val
            - (g.w.users j).rewards_per_token_paid.val : Nat) : ℚ)
            = (g.w.pool.rewards_per_token_stored.val : ℚ) - (g.w.users j).rewards_per_token_paid.val :=
          by push_cast [Nat.cast_sub hvq]; ring
        calc (((g.w.users j).staked_balance.val * (g.w.pool.rewards_per_token_stored.val
              - (g.w.users j).rewards_per_token_paid.val) / P : Nat) : ℚ)
            ≤ (((g.w.users j).staked_balance.val * (g.w.pool.rewards_per_token_stored.val
              - (g.w.users j).rewards_per_token_paid.val) : Nat) : ℚ) / P := Nat.cast_div_le
          _ = _ := by push_cast [hcast]; ring
      · rw [hq, Nat.sub_self, Nat.mul_zero, Nat.zero_div]
        exact_mod_cast uncredited_nonneg _ _ _ (hC j)
    intro i
    simp only
    rw [hr]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, hp, sub_self, mul_zero, zero_div, add_zero]
      have := hG i
      push_cast
      linarith
    · rw [Function.update_of_ne hij, hw i hij]
      exact hG i
  | cumul w' epoch hs hw hf =>
    obtain ⟨-, -, -, -, -, -, -, hc⟩ := hf
    intro i
    simp only
    rw [hw]
    have hslice : (0 : ℚ) ≤ ((g.w.users i).staked_balance.val : ℚ)
        * g.w.pool.pending_rewards.val / g.w.pool.total_staked.val := by positivity
    rcases hc with ⟨-, he, -⟩ | ⟨-, hT, he, -⟩
    · rw [he]; have := hG i; linarith
    · have hd : (w'.pool.rewards_per_token_stored.val : ℚ)
          = g.w.pool.rewards_per_token_stored.val
            + ((g.w.pool.pending_rewards.val * P / g.w.pool.total_staked.val : Nat) : ℚ) := by
        rw [he]; push_cast; ring
      have hfl : ((g.w.pool.pending_rewards.val * P / g.w.pool.total_staked.val : Nat) : ℚ)
          ≤ ((g.w.pool.pending_rewards.val * P : Nat) : ℚ) / g.w.pool.total_staked.val :=
        Nat.cast_div_le
      have hTpos : (0 : ℚ) < g.w.pool.total_staked.val := by
        have : 0 < g.w.pool.total_staked.val := Nat.pos_of_ne_zero hT
        exact_mod_cast this
      have hstep : ((g.w.users i).staked_balance.val : ℚ)
            * ((g.w.pool.pending_rewards.val * P / g.w.pool.total_staked.val : Nat) : ℚ) / P
          ≤ ((g.w.users i).staked_balance.val : ℚ) * g.w.pool.pending_rewards.val
            / g.w.pool.total_staked.val := by
        calc ((g.w.users i).staked_balance.val : ℚ)
              * ((g.w.pool.pending_rewards.val * P / g.w.pool.total_staked.val : Nat) : ℚ) / P
            ≤ ((g.w.users i).staked_balance.val : ℚ)
              * (((g.w.pool.pending_rewards.val * P : Nat) : ℚ) / g.w.pool.total_staked.val) / P := by
              gcongr
          _ = _ := by push_cast; field_simp
      have := hG i
      rw [hd]
      have hsplit : ((g.w.users i).staked_balance.val : ℚ)
            * ((g.w.pool.rewards_per_token_stored.val : ℚ)
              + ((g.w.pool.pending_rewards.val * P / g.w.pool.total_staked.val : Nat) : ℚ)
              - (g.w.users i).rewards_per_token_paid.val) / P
          = ((g.w.users i).staked_balance.val : ℚ)
            * ((g.w.pool.rewards_per_token_stored.val : ℚ)
              - (g.w.users i).rewards_per_token_paid.val) / P
          + ((g.w.users i).staked_balance.val : ℚ)
            * ((g.w.pool.pending_rewards.val * P / g.w.pool.total_staked.val : Nat) : ℚ) / P := by
        ring
      rw [hsplit]
      linarith
  | other w' hs hw hr =>
    intro i
    simp only
    rw [hw, hr]
    exact hG i

/-- Both invariants hold after any ghost run. -/
theorem ginv_forever (m : Nat) (g g' : GWorld ι) (hrun : Relation.ReflTransGen (GStep m) g g')
    (h0 : SInv m g.w) (hG0 : GInv g) : SInv m g'.w ∧ GInv g' := by
  induction hrun with
  | refl => exact ⟨h0, hG0⟩
  | tail _ hs ih =>
    exact ⟨sstep_preserves m _ _ (gstep_sstep m _ _ hs) ih.1,
      gstep_preserves_ginv m _ _ hs ih.1 ih.2⟩

/-- Every real run can be followed by the ghost counters, from any starting counters. -/
theorem srun_lifts (m : Nat) (w w' : SWorld ι) (hrun : Relation.ReflTransGen (SStep m) w w')
    (share : ι → ℚ) (credited : ι → Nat) :
    ∃ g', Relation.ReflTransGen (GStep m) ⟨w, share, credited⟩ g' ∧ g'.w = w' := by
  induction hrun with
  | refl => exact ⟨_, .refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨g1, hr1, hw1⟩ := ih
    obtain ⟨g2, hs2, hw2⟩ := sstep_lifts m g1.w _ g1.share g1.credited (hw1 ▸ hs)
    exact ⟨g2, .tail hr1 hs2, hw2⟩

/-- **Target 5 over any run.** Start from a fresh pool (every position empty) with both counters
    at 0. After any sequence of live instructions, every position's lifetime credit (claimed +
    forfeited + still held) is at most its exact pro-rata share of the rewards finalised while
    it held a balance. -/
theorem lifetime_credit_le_share (m : Nat) (w0 : SWorld ι) (g : GWorld ι)
    (hrun : Relation.ReflTransGen (GStep m) ⟨w0, fun _ => 0, fun _ => 0⟩ g)
    (h0 : SInv m w0) (hz : ∀ i, (w0.users i).staked_balance.val = 0) (i : ι) :
    (g.credited i : ℚ) ≤ g.share i := by
  have hG0 : GInv (⟨w0, fun _ => 0, fun _ => 0⟩ : GWorld ι) := by
    intro i; simp [hz i]
  obtain ⟨⟨hC, -, -, -⟩, hG⟩ := ginv_forever m _ g hrun h0 hG0
  have := hG i
  have := uncredited_nonneg (g.w.users i).staked_balance.val
    g.w.pool.rewards_per_token_stored.val _ (hC i)
  linarith

end Lifetime

/-! ## Non-vacuity: the live init + stake run lifts to a ghost run satisfying every hypothesis -/
section Witnesses
open FffProofs.Staking.Witness

theorem lifetime_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ g : GWorld Unit,
      Relation.ReflTransGen (GStep 0) ⟨⟨pool0, fun _ : Unit => user0, 0⟩, fun _ => 0, fun _ => 0⟩ g ∧
      SInv 0 (⟨pool0, fun _ : Unit => user0, 0⟩ : SWorld Unit) ∧
      (∀ i, ((fun _ : Unit => user0) i).staked_balance.val = 0) ∧
      0 < (g.w.users ()).staked_balance.val := by
  obtain ⟨ctxs, hs, hI, -, hrun⟩ := nobrick_not_vacuous c hclk hcpi
  obtain ⟨g, hg, hgw⟩ := srun_lifts 0 _ _ hrun (fun _ => 0) (fun _ => 0)
  refine ⟨g, hg, hI, fun _ => by simp [user0], ?_⟩
  rw [hgw]; simp only [Function.update_self]
  obtain ⟨_, _, _, _, _, _, _, _, b, -, -, -, -, -, -, -, -, -, -, -, hus, hb, -⟩ :=
    stake_ok_inv stakeCtx ctxs 5#u64 _ hclk hs
  rw [hus]; simp only; rw [hb]; simp

end Witnesses

end FffProofs.Staking
