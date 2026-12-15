/- Target 5 on live bytes: chains of successful `update_cumulative` runs (the live handler,
   machine-translated) composed with the live `update_rewards` helper. -/
import FffProofs.UpdateCumulative
open Aeneas Aeneas.Std Result fff_staking

namespace FffProofs.Staking

/-- Every successful run adds exactly `rpt pending total_staked` to the accumulator (this is 0
    when nothing is pending or nothing is staked, since x / 0 = 0 for naturals). -/
theorem handler_ok_rpt (ctx ctx' : Ctx) (epoch : U32)
    (r : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok r)
    (h : instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx')) :
    ctx'.accounts.stake_pool.data.rewards_per_token_stored.val
      = ctx.accounts.stake_pool.data.rewards_per_token_stored.val
        + rpt ctx.accounts.stake_pool.data.pending_rewards.val
              ctx.accounts.stake_pool.data.total_staked.val := by
  obtain ⟨-, -, -, -, -, -, -, hc⟩ := handler_ok_inv ctx ctx' epoch r hclk h
  rcases hc with ⟨hz, he, -⟩ | ⟨-, -, he, -⟩
  · rw [he, rpt]; rcases hz with hz | hz <;> simp [hz]
  · rw [he, rpt]

/-- A chain of successful `update_cumulative` runs from `c` to `c'`. Between runs other
    instructions may change the pool (deposits, stakes); `Chain.gap` allows any change that
    leaves the accumulator alone. Only `update_cumulative` writes the accumulator in the live
    program after initialisation (checked by `git grep` at 09fa2c6fc: the other writes are
    `initialize_stake_pool.rs:136`, which sets it to 0 once, and the dead `add_to_cumulative`).
    The list records (pending, total_staked) of each run. -/
inductive Chain : Ctx → Ctx → List (Nat × Nat) → Prop
  | nil (c : Ctx) : Chain c c []
  | gap (c c' c'' : Ctx) (es : List (Nat × Nat))
      (hs : c'.accounts.stake_pool.data.rewards_per_token_stored
            = c.accounts.stake_pool.data.rewards_per_token_stored)
      (rest : Chain c' c'' es) : Chain c c'' es
  | run (c c' c'' : Ctx) (epoch : U32)
      (r : core.result.Result anchor_lang.Clock anchor_lang.error.Error) (es : List (Nat × Nat))
      (hclk : anchor_lang.Clock.get = ok r)
      (h : instructions.update_cumulative.handler c epoch = ok (.Ok (), c'))
      (rest : Chain c' c'' es) :
      Chain c c'' ((c.accounts.stake_pool.data.pending_rewards.val,
                    c.accounts.stake_pool.data.total_staked.val) :: es)

theorem chain_growth {c c'' : Ctx} {es : List (Nat × Nat)} (h : Chain c c'' es) :
    c''.accounts.stake_pool.data.rewards_per_token_stored.val
      = c.accounts.stake_pool.data.rewards_per_token_stored.val
        + (es.map (fun e => rpt e.1 e.2)).sum := by
  induction h with
  | nil => simp
  | gap c c' c'' es hs rest ih => rw [ih, hs]
  | run c c' c'' epoch r es hclk h rest ih =>
    rw [ih, handler_ok_rpt c c' epoch r hclk h]; simp [Nat.add_assoc]

/-- Target 5(b), on live bytes. A user whose balance b was constant over a chain of epoch
    finalisations, and whose checkpoint was the accumulator at the start of the chain, is credited
    by the live `update_rewards` at most their exact pro-rata share Σ b × pending_e / total_e of
    the rewards finalised in that chain. (Runs with total_staked = 0 credit nothing and are
    excluded by the hypothesis; on mainnet the dead stake makes total_staked ≥ 1 MOTION.) -/
theorem live_credit_le_pro_rata {c c'' : Ctx} {es : List (Nat × Nat)} (hch : Chain c c'' es)
    (hT : ∀ e ∈ es, 0 < e.2)
    (user : state.user_stake.UserStake) (clk : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok clk))
    (hpaid : user.rewards_per_token_paid = c.accounts.stake_pool.data.rewards_per_token_stored)
    (hmul : user.staked_balance.val
        * (c''.accounts.stake_pool.data.rewards_per_token_stored.val
           - user.rewards_per_token_paid.val) ≤ U128.max)
    (hadd : user.rewards_earned.val + user.staked_balance.val
        * (c''.accounts.stake_pool.data.rewards_per_token_stored.val
           - user.rewards_per_token_paid.val) / P ≤ U64.max) :
    ∃ e : U64,
      helpers.math.update_rewards c''.accounts.stake_pool.data user =
        ok (.Ok (), { user with
          rewards_per_token_paid := c''.accounts.stake_pool.data.rewards_per_token_stored,
          rewards_earned := e, last_update_slot := clk.slot }) ∧
      ((e.val - user.rewards_earned.val : Nat) : ℚ)
        ≤ (es.map (fun x => (user.staked_balance.val * x.1 : ℚ) / x.2)).sum := by
  have hg := chain_growth hch
  have hle : user.rewards_per_token_paid.val
      ≤ c''.accounts.stake_pool.data.rewards_per_token_stored.val := by rw [hpaid, hg]; omega
  obtain ⟨e, he, hev⟩ := update_rewards_spec _ user clk hclk hle hmul hadd
  refine ⟨e, he, ?_⟩
  have hd : c''.accounts.stake_pool.data.rewards_per_token_stored.val
      - user.rewards_per_token_paid.val = (es.map (fun e => rpt e.1 e.2)).sum := by
    rw [hpaid, hg]; omega
  rw [hev, hd, Nat.add_sub_cancel_left]
  exact credit_le_pro_rata _ es hT

end FffProofs.Staking
