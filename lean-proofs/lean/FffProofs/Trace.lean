/- Target 1 (solvency) and target 9 (the accumulator add is never the add that fails) over ANY
   sequence of live staking instructions.

   The world is the pool, every position (an indexed family over a finite type, including
   never-used positions, which Anchor creates zeroed) and the escrow's lamports. Each step is a
   successful run of one LIVE handler on the current state, or an outside step that can only add
   lamports to the escrow (only the staking program can debit its escrow PDA).

   Invariant `SInv`: every checkpoint ≤ accumulator (Ckpt); total_staked = 1 MOTION dead stake +
   Σ balances (Books); rent minimum + everything owed ≤ escrow (Solvent); and
   accumulator ≤ total_distributed × 10^12 (AccBound, new here). It holds right after the live
   `initialize_stake_pool` (`init_live_sinv`) and every step keeps it (`sinv_forever`).

   About the clock: `Clock::get()` is one opaque constant in the model, so every step sees the
   same (unknown) clock. Nothing in this invariant reads the clock: each step theorem holds for
   ANY clock value. So one clock is no restriction here. Statements that compare times across
   instructions (cooldowns) are out of scope for this file.

   Assumptions, beyond those of the handler theorems: the Tax program transfers `amount` into
   escrow right before it calls `deposit_rewards(amount)` (the Tax side, see `TaxDeposit.lean`);
   the rent-exempt minimum the runtime reports is the same `m` throughout; Anchor's checks (each
   handler runs on the one pool and the one escrow, and on position j's account). -/
import FffProofs.InitDeposit
open Aeneas Aeneas.Std Result fff_staking
namespace FffProofs.Staking

/-- 10^12 = 10^18 (PRECISION) / 10^6 (MINIMUM_STAKE). -/
abbrev AccScale : Nat := 1000000000000

/-- The accumulator never runs ahead of 10^12 × the lamports ever distributed. -/
def AccBound (pool : Pool) : Prop :=
  pool.rewards_per_token_stored.val ≤ pool.total_distributed.val * AccScale

/-- One epoch's accumulator step is at most pending × 10^12 while total_staked ≥ 1 MOTION. -/
theorem acc_step_le (p T : Nat) (hT : MinStake ≤ T) : p * P / T ≤ p * AccScale := by
  apply Nat.div_le_of_le_mul
  calc p * P = MinStake * (p * AccScale) := by simp only [P, MinStake, AccScale]; ring
    _ ≤ T * (p * AccScale) := Nat.mul_le_mul_right _ hT

/-- Target 9, derived: while AccBound holds and total_staked ≥ 1 MOTION, the accumulator add in
    `update_cumulative` fits in a u128 whenever the `total_distributed` add fits in a u64. So the
    accumulator add is never the one that fails: the binding limit is total_distributed. -/
theorem acc_add_fits_of_bound (pool : Pool) (hA : AccBound pool)
    (hT : MinStake ≤ pool.total_staked.val)
    (hD : pool.total_distributed.val + pool.pending_rewards.val ≤ U64.max) :
    pool.rewards_per_token_stored.val + pool.pending_rewards.val * P / pool.total_staked.val
      ≤ U128.max := by
  have h1 := acc_step_le pool.pending_rewards.val pool.total_staked.val hT
  unfold AccBound at hA
  rw [U64.max_eq] at hD
  rw [U128.max_eq]
  have : (pool.total_distributed.val + pool.pending_rewards.val) * AccScale
      ≤ 18446744073709551615 * AccScale := Nat.mul_le_mul_right _ hD
  simp only [AccScale] at *
  omega

/-- Target 9 on the live handler, as a liveness statement: with the invariant in place, a
    `update_cumulative` for a new epoch succeeds whenever the lifetime total_distributed counter
    can absorb this epoch's pending rewards. -/
theorem update_cumulative_succeeds (ctx : Ctx) (epoch : U32) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hnew : ctx.accounts.stake_pool.data.last_update_epoch.val < epoch.val)
    (hA : AccBound ctx.accounts.stake_pool.data)
    (hT : MinStake ≤ ctx.accounts.stake_pool.data.total_staked.val)
    (hD : ctx.accounts.stake_pool.data.total_distributed.val
            + ctx.accounts.stake_pool.data.pending_rewards.val ≤ U64.max) :
    ∃ ctx', instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx') := by
  by_cases hp : ctx.accounts.stake_pool.data.pending_rewards.val = 0
  · obtain ⟨ctx', h, -⟩ := handler_skip ctx epoch c hclk hnew (Or.inl hp)
    exact ⟨ctx', h⟩
  · obtain ⟨ctx', -, -, h, -⟩ := handler_distribute ctx epoch c hclk hnew hp (by simp only [MinStake] at hT; omega)
      (acc_add_fits_of_bound _ hA hT hD) hD
    exact ⟨ctx', h⟩

/-- `update_cumulative` keeps AccBound (needs total_staked ≥ 1 MOTION, which Books gives). -/
theorem update_cumulative_keeps_accbound (ctx ctx' : Ctx) (epoch : U32)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx'))
    (hT : MinStake ≤ ctx.accounts.stake_pool.data.total_staked.val)
    (hA : AccBound ctx.accounts.stake_pool.data) : AccBound ctx'.accounts.stake_pool.data := by
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := handler_ok_inv ctx ctx' epoch rc hclk h
  unfold AccBound at *
  rcases hc with ⟨-, he, hd⟩ | ⟨-, -, he, hd⟩
  · rw [he, hd]; exact hA
  · rw [he, hd, Nat.add_mul]
    exact Nat.add_le_add hA (acc_step_le _ _ hT)

/-- Books with 1 MOTION of dead stake gives total_staked ≥ 1 MOTION. -/
theorem books_min {ι : Type} [Fintype ι] (pool : Pool) (users : ι → UserStake)
    (hB : Books constants.MINIMUM_STAKE.val pool users) : MinStake ≤ pool.total_staked.val := by
  unfold Books at hB
  have : constants.MINIMUM_STAKE.val = MinStake := by simp [constants.MINIMUM_STAKE]
  omega


/-! ## Any sequence of live staking instructions -/

section Trace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The staking world: the pool, every position, and the escrow's lamports. -/
structure SWorld (ι : Type) where
  pool : Pool
  users : ι → UserStake
  escrow : Nat

/-- The combined invariant (dead stake = MINIMUM_STAKE, rent-exempt minimum `m`). -/
def SInv (m : Nat) (w : SWorld ι) : Prop :=
  Ckpt w.pool w.users ∧ Books constants.MINIMUM_STAKE.val w.pool w.users ∧
  Solvent m w.escrow w.pool w.users ∧ AccBound w.pool

/-- One step: a successful run of a live handler on the current state, or an outside step. -/
inductive SStep (m : Nat) : SWorld ι → SWorld ι → Prop
  | claim (w : SWorld ι) (ctx ctx' : ClaimCtx) (j : ι) (rc) (rent) (mu : U64)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
        = ok (.Ok rent))
      (hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok mu)
      (hm : mu.val = m)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (hj : w.users j = ctx.accounts.user_stake.data)
      (he : ctx.accounts.escrow_vault.lamports.val = w.escrow)
      (h : instructions.claim.handler ctx = ok (.Ok (), ctx')) :
      SStep m w ⟨ctx'.accounts.stake_pool.data,
        Function.update w.users j ctx'.accounts.user_stake.data,
        ctx'.accounts.escrow_vault.lamports.val⟩
  | stake (w : SWorld ι) (ctx ctx' : StakeCtx) (amount : U64) (j : ι) (rc)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (hj : w.users j = ctx.accounts.user_stake.data)
      (h : instructions.stake.handler ctx amount = ok (.Ok (), ctx')) :
      SStep m w ⟨ctx'.accounts.stake_pool.data,
        Function.update w.users j ctx'.accounts.user_stake.data, w.escrow⟩
  | unstake (w : SWorld ι) (ctx ctx' : UnstakeCtx) (amount : U64) (j : ι) (rc)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (hj : w.users j = ctx.accounts.user_stake.data)
      (h : instructions.unstake.handler ctx amount = ok (.Ok (), ctx')) :
      SStep m w ⟨ctx'.accounts.stake_pool.data,
        Function.update w.users j ctx'.accounts.user_stake.data, w.escrow⟩
  | updateCumulative (w : SWorld ι) (ctx ctx' : Ctx) (epoch : U32) (rc)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx')) :
      SStep m w ⟨ctx'.accounts.stake_pool.data, w.users, w.escrow⟩
  /-- The Tax program sends `amount` lamports to escrow, then calls `deposit_rewards(amount)`. -/
  | deposit (w : SWorld ι) (ctx ctx' : DepositCtx) (amount : U64) (rc)
      (hclk : anchor_lang.Clock.get = ok rc)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (h : instructions.deposit_rewards.handler ctx amount = ok (.Ok (), ctx')) :
      SStep m w ⟨ctx'.accounts.stake_pool.data, w.users, w.escrow + amount.val⟩
  /-- Anything outside the staking program: it cannot debit the escrow PDA or write the pool or
      positions, but anyone may send lamports to the escrow. -/
  | outside (w : SWorld ι) (e' : Nat) (he : w.escrow ≤ e') :
      SStep m w ⟨w.pool, w.users, e'⟩

theorem solvent_mono (m e e' : Nat) (pool : Pool) (users : ι → UserStake)
    (hS : Solvent m e pool users) (he : e ≤ e') : Solvent m e' pool users := by
  unfold Solvent at *
  exact le_trans hS (by exact_mod_cast he)

/-- Every step keeps the invariant. -/
theorem sstep_preserves (m : Nat) (w w' : SWorld ι) (hs : SStep m w w') (hI : SInv m w) :
    SInv m w' := by
  obtain ⟨hC, hB, hS, hA⟩ := hI
  cases hs with
  | claim ctx ctx' j rc rent mu hclk hrent hmin hm hpool hj he h =>
    rw [← hpool] at hC hB hS hA; subst hm
    rw [← he] at hS
    obtain ⟨h1, h2, h3⟩ := claim_preserves ctx ctx' w.users j _ rc hclk rent hrent mu hmin hj h
      hC hB hS
    refine ⟨h1, h2, h3, ?_⟩
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ :=
      claim_ok_inv ctx ctx' rc hclk rent hrent mu hmin h
    unfold AccBound at *; rw [hp]; exact hA
  | stake ctx ctx' amount j rc hclk hpool hj h =>
    rw [← hpool] at hC hB hS hA
    obtain ⟨h1, h2, h3⟩ := stake_preserves ctx ctx' amount w.users j _ _ _ rc hclk hj h hC hB hS
    refine ⟨h1, h2, h3, ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, hp, -⟩ :=
      stake_ok_inv ctx ctx' amount rc hclk h
    unfold AccBound at *; rw [hp]; exact hA
  | unstake ctx ctx' amount j rc hclk hpool hj h =>
    rw [← hpool] at hC hB hS hA
    obtain ⟨h1, h2, h3⟩ := unstake_preserves ctx ctx' amount w.users j _ _ _ rc hclk hj h
      hC hB hS
    refine ⟨h1, h2, h3, ?_⟩
    obtain ⟨hr, hd⟩ := unstake_keeps_acc_fields ctx ctx' amount rc hclk h
    unfold AccBound at *; rw [hr, hd]; exact hA
  | updateCumulative ctx ctx' epoch rc hclk hpool h =>
    rw [← hpool] at hC hB hS hA
    obtain ⟨h1, h2, h3⟩ := update_cumulative_preserves ctx ctx' epoch w.users _ _ _ rc hclk h hC hB hS
    exact ⟨h1, h2, h3, update_cumulative_keeps_accbound ctx ctx' epoch rc hclk h (books_min _ _ hB) hA⟩
  | deposit ctx ctx' amount rc hclk hpool h =>
    rw [← hpool] at hC hB hS hA
    obtain ⟨h1, h2, h3⟩ := deposit_live_preserves ctx ctx' amount rc hclk h w.users _ _ _ hC hB hS
    refine ⟨h1, h2, h3, ?_⟩
    obtain ⟨p, -, -, -, hp, -, -⟩ := deposit_ok_inv ctx ctx' amount rc hclk h
    unfold AccBound at *; rw [hp]; exact hA
  | outside e' he =>
    exact ⟨hC, hB, solvent_mono _ _ _ _ _ hS he, hA⟩

/-- **Target 1 over any run.** From a state where the invariant holds (e.g. right after the
    live `initialize_stake_pool`, `init_live_sinv`), it holds after any sequence of steps. -/
theorem sinv_forever (m : Nat) (w w' : SWorld ι) (hrun : Relation.ReflTransGen (SStep m) w w')
    (h0 : SInv m w) : SInv m w' := by
  induction hrun with
  | refl => exact h0
  | tail _ hs ih => exact sstep_preserves m _ _ hs ih

/-- The base case on the live `initialize_stake_pool`. -/
theorem init_live_sinv (ctx ctx' : InitCtx)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.initialize_stake_pool.handler ctx = ok (.Ok (), ctx'))
    (users : ι → UserStake) (m e : Nat)
    (hu : ∀ i, (users i).rewards_earned.val = 0 ∧ (users i).staked_balance.val = 0 ∧
      (users i).rewards_per_token_paid.val = 0)
    (he : m ≤ e) :
    SInv m (⟨ctx'.accounts.stake_pool.data, users, e⟩ : SWorld ι) := by
  obtain ⟨h1, h2, h3⟩ := init_live_solvent ctx ctx' rc hclk h users m e hu he
  obtain ⟨-, hp, -, -⟩ := init_ok_inv ctx ctx' rc hclk h
  exact ⟨h1, h2, h3, by unfold AccBound; rw [hp]; simp⟩

/-- Consequences along any run from a fresh pool: escrow covers every position's claim, and
    the next `update_cumulative` for a new epoch succeeds unless the lifetime
    total_distributed counter would pass u64::MAX. -/
theorem run_consequences (m : Nat) (w0 w : SWorld ι)
    (hrun : Relation.ReflTransGen (SStep m) w0 w) (h0 : SInv m w0) :
    (∀ j, (m : ℚ) + owedQ w.pool.rewards_per_token_stored.val (w.users j) ≤ w.escrow) ∧
    (∀ (ctx : Ctx) (epoch : U32) (c : anchor_lang.Clock),
      anchor_lang.Clock.get = ok (.Ok c) → ctx.accounts.stake_pool.data = w.pool →
      ctx.accounts.stake_pool.data.last_update_epoch.val < epoch.val →
      w.pool.total_distributed.val + w.pool.pending_rewards.val ≤ U64.max →
      ∃ ctx', instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx')) := by
  obtain ⟨hC, hB, hS, hA⟩ := sinv_forever m w0 w hrun h0
  refine ⟨fun j => solvent_covers_each _ _ _ _ hC hS j, ?_⟩
  intro ctx epoch c hclk hpool hnew hD
  rw [← hpool] at hA hB hD
  exact update_cumulative_succeeds ctx epoch c hclk hnew hA (books_min _ _ hB) hD

end Trace

/-! ## Non-vacuity: a real run (live init, then a live stake) satisfies every hypothesis -/
section Witnesses
open FffProofs.Staking.Witness

theorem trace_not_vacuous (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, helpers.transfer.transfer_checked_with_hook a b d e f g h i j
      = ok (.Ok ())) :
    ∃ ctxi ctxs : _, instructions.initialize_stake_pool.handler initCtx = ok (.Ok (), ctxi) ∧
      ctxi.accounts.stake_pool.data = pool0 ∧
      SInv 0 (⟨pool0, fun _ : Unit => user0, 0⟩ : SWorld Unit) ∧
      instructions.stake.handler stakeCtx 5#u64 = ok (.Ok (), ctxs) ∧
      SStep 0 (⟨pool0, fun _ : Unit => user0, 0⟩ : SWorld Unit)
        ⟨ctxs.accounts.stake_pool.data, Function.update (fun _ : Unit => user0) ()
          ctxs.accounts.user_stake.data, 0⟩ := by
  obtain ⟨ctxi, hi⟩ := init_reachable c hclk hcpi
  obtain ⟨ctxs, hs⟩ := stake_reachable c hclk hcpi
  obtain ⟨-, hp, -, -⟩ := init_ok_inv initCtx ctxi _ hclk hi
  have hp0 : ctxi.accounts.stake_pool.data = pool0 := by
    rw [hp]; simp [pool0, constants.MINIMUM_STAKE, initCtx]
  have hI := init_live_sinv initCtx ctxi _ hclk hi (fun _ : Unit => user0) 0 0
    (fun _ => by simp [user0]) le_rfl
  rw [hp0] at hI
  exact ⟨ctxi, ctxs, hi, hp0, hI, hs, SStep.stake _ stakeCtx ctxs 5#u64 () _ hclk rfl rfl hs⟩

end Witnesses

end FffProofs.Staking
