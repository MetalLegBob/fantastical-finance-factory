/- Target 77: adding liquidity moves the pool price by less than one raw unit of quote, and a run
   of adds can only walk the price down, by less than one raw unit (on the starting faction
   reserve) per add.

   "Price" is quote raw units per faction raw unit, reserve_quote / reserve_faction, oriented by
   the live `faction_side_is_a` on the pool's stored mints (fixed for the pool's life,
   `add_orient_fixed`). The add charges quote = floor(faction_amount × reserve_quote /
   reserve_faction) (`compute_quote_side`, `add_liquidity_double_sided.rs:108-130`). -/
import FffProofs.Amm2Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Field.Basic
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm

theorem U128.checked_div_zero (x y : U128) (h : y.val = 0) : U128.checked_div x y = none := by
  have := U128.checked_div_bv_spec x y
  split at this
  · omega
  · assumption

/-- The live `compute_quote_side`, inverted: on `Ok q`, the faction reserve is > 0 and
    q = floor(fa × rq / rf), 0 < q ≤ max_quote. -/
theorem compute_quote_ok (fa rq rf mq q : U64)
    (h : instructions.add_liquidity_double_sided.compute_quote_side fa rq rf mq = ok (.Ok q)) :
    0 < rf.val ∧ q.val = fa.val * rq.val / rf.val ∧ 0 < q.val ∧ q.val ≤ mq.val := by
  have cF := U64.cast_U128_val_eq fa; have cQ := U64.cast_U128_val_eq rq
  have cR := U64.cast_U128_val_eq rf; have cM := U64.cast_U128_val_eq mq
  have b1 := FffProofs.U64.val_le_max fa; have b2 := FffProofs.U64.val_le_max rq
  obtain ⟨m, hm, hmv⟩ := FffProofs.U128.checked_mul_of_le (UScalar.cast .U128 fa)
    (UScalar.cast .U128 rq) (by rw [cF, cQ, U128.max_eq]; nlinarith)
  unfold instructions.add_liquidity_double_sided.compute_quote_side at h
  by_cases hr : rf.val = 0
  · have hz := U128.checked_div_zero m (UScalar.cast .U128 rf) (by rw [cR]; exact hr)
    simp [hm, hz, amm_unfold] at h
  obtain ⟨d, hd, hdv⟩ := FffProofs.U128.checked_div_of_ne m (UScalar.cast .U128 rf)
    (by rw [cR]; exact hr)
  rw [hmv, cF, cQ, cR] at hdv
  by_cases hd0 : d = 0#u128
  · simp [hm, hd, hd0, amm_unfold] at h
  by_cases hgt : mq.val < d.val
  · have : d > UScalar.cast .U128 mq := by
      show (UScalar.cast .U128 mq).val < d.val; rw [cM]; exact hgt
    simp [hm, hd, hd0, hgt, amm_unfold] at h
  have hle : ¬ d > UScalar.cast .U128 mq := by
    show ¬ (UScalar.cast .U128 mq).val < d.val; rw [cM]; omega
  have hdmax : d.val ≤ U64.max := by
    have := FffProofs.U64.val_le_max mq; rw [U64.max_eq]; omega
  simp [hm, hd, hd0, hgt, amm_try_from_eq d hdmax, amm_unfold] at h
  have hq : q.val = d.val := by rw [← h, FffProofs.cast_U64_val_of_le d hdmax]
  have hd0' : d.val ≠ 0 := by
    intro e; apply hd0; exact UScalar.eq_of_val_eq (by simp [e])
  refine ⟨by omega, by rw [hq, hdv], by omega, by omega⟩

/-- Faction-side and quote-side reserves for an orientation. -/
def fres (fia : Bool) (p : state.pool.PoolState) : Nat :=
  if fia then p.reserve_a.val else p.reserve_b.val
def qres (fia : Bool) (p : state.pool.PoolState) : Nat :=
  if fia then p.reserve_b.val else p.reserve_a.val

/-- **Target 77, one add (live handler).** With the pool's orientation `fia`: the faction side
    grows by exactly `faction_amount`, the quote side by Q with
    Q·rf ≤ fa·rq < (Q + 1)·rf (Q is fa × price rounded down, short by less than one raw unit of
    quote), so the new price is ≤ the old (rq'·rf ≤ rq·rf') and the old price is below the new
    price plus one raw unit of quote spread over the new faction reserve (rq·rf' < (rq' + 1)·rf). -/
theorem add_price_step (ctx ctx' : AddCtx) (fa mq : U64)
    (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx')) :
    ∃ fia Q,
      instructions.add_liquidity_double_sided.faction_side_is_a ctx.accounts.pool.data.mint_a
        ctx.accounts.pool.data.mint_b = ok (.Ok fia) ∧
      0 < fa.val ∧ 0 < fres fia ctx.accounts.pool.data ∧ 0 < Q ∧
      fres fia ctx'.accounts.pool.data = fres fia ctx.accounts.pool.data + fa.val ∧
      qres fia ctx'.accounts.pool.data = qres fia ctx.accounts.pool.data + Q ∧
      Q * fres fia ctx.accounts.pool.data ≤ fa.val * qres fia ctx.accounts.pool.data ∧
      fa.val * qres fia ctx.accounts.pool.data < (Q + 1) * fres fia ctx.accounts.pool.data ∧
      qres fia ctx'.accounts.pool.data * fres fia ctx.accounts.pool.data ≤
        qres fia ctx.accounts.pool.data * fres fia ctx'.accounts.pool.data ∧
      qres fia ctx.accounts.pool.data * fres fia ctx'.accounts.pool.data <
        (qres fia ctx'.accounts.pool.data + 1) * fres fia ctx.accounts.pool.data := by
  obtain ⟨_ep, _db, _sl, _cfg, _rest, fia, q, ra', rb', -, -, -, -, -, -, hfa, -, -, hfs, -, -, hq,
    hadds, hd, -⟩ := add_ok_inv ctx ctx' fa mq h
  have core : ∀ (rf rq rf' rq' : Nat), 0 < rf → rf' = rf + fa.val → rq' = rq + q.val →
      q.val = fa.val * rq / rf →
      q.val * rf ≤ fa.val * rq ∧ fa.val * rq < (q.val + 1) * rf ∧
      rq' * rf ≤ rq * rf' ∧ rq * rf' < (rq' + 1) * rf := by
    intro rf rq rf' rq' hrf e1 e2 e3
    have l1 : q.val * rf ≤ fa.val * rq := by rw [e3]; exact Nat.div_mul_le_self _ _
    have l2 : fa.val * rq < (q.val + 1) * rf := by
      rw [e3]; have := Nat.div_add_mod (fa.val * rq) rf; have := Nat.mod_lt (fa.val * rq) hrf
      nlinarith
    refine ⟨l1, l2, ?_, ?_⟩
    · rw [e1, e2]; nlinarith
    · rw [e1, e2]; nlinarith
  refine ⟨fia, q.val, hfs, hfa, ?_⟩
  cases fia with
  | true =>
    obtain ⟨rfp, qv, qpos, -⟩ := compute_quote_ok _ _ _ _ _ hq
    obtain ⟨h1, h2⟩ := hadds
    have e1 := U64.checked_add_some _ _ _ h1; have e2 := U64.checked_add_some _ _ _ h2
    simp only [fres, qres, ite_true] at *
    rw [hd]; simp only
    have := core _ _ _ _ rfp e1 e2 qv
    exact ⟨rfp, qpos, e1, e2, this⟩
  | false =>
    obtain ⟨rfp, qv, qpos, -⟩ := compute_quote_ok _ _ _ _ _ hq
    obtain ⟨h1, h2⟩ := hadds
    have e1 := U64.checked_add_some _ _ _ h1; have e2 := U64.checked_add_some _ _ _ h2
    simp only [fres, qres, Bool.false_eq_true, ite_false] at *
    rw [hd]; simp only
    have := core _ _ _ _ rfp e2 e1 qv
    exact ⟨rfp, qpos, e2, e1, this⟩

/-- One successful add on a pool whose orientation is `fia`. -/
def AddStepO (fia : Bool) (p q : state.pool.PoolState) : Prop :=
  ∃ (ctx ctx' : AddCtx) (fa mq : U64),
    instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx') ∧
    ctx.accounts.pool.data = p ∧ ctx'.accounts.pool.data = q ∧
    instructions.add_liquidity_double_sided.faction_side_is_a p.mint_a p.mint_b = ok (.Ok fia)

/-- Every successful add is an `AddStepO` for its pool's orientation. -/
theorem add_step_orient (ctx ctx' : AddCtx) (fa mq : U64)
    (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx')) :
    ∃ fia, AddStepO fia ctx.accounts.pool.data ctx'.accounts.pool.data := by
  obtain ⟨fia, -, hfs, -⟩ := add_price_step ctx ctx' fa mq h
  exact ⟨fia, ctx, ctx', fa, mq, h, rfl, rfl, hfs⟩

/-- The orientation never changes: an add keeps the stored mints. -/
theorem add_orient_fixed (fia : Bool) (p q : state.pool.PoolState) (hs : AddStepO fia p q) :
    instructions.add_liquidity_double_sided.faction_side_is_a q.mint_a q.mint_b = ok (.Ok fia) := by
  obtain ⟨ctx, ctx', fa, mq, h, rfl, rfl, hf⟩ := hs
  have := (astep_same_keys _ _ (AStep.add ctx ctx' fa mq h)).1
  unfold SameKeys at this; rw [this]; exact hf

/-- `n` successful adds in a row on one pool. -/
inductive AddChain (fia : Bool) : Nat → state.pool.PoolState → state.pool.PoolState → Prop
  | nil (p) : AddChain fia 0 p p
  | cons (n p q r) : AddChain fia n p q → AddStepO fia q r → AddChain fia (n + 1) p r

/-- The pool price, quote raw units per faction raw unit. -/
noncomputable def price (fia : Bool) (p : state.pool.PoolState) : ℚ :=
  (qres fia p : ℚ) / (fres fia p : ℚ)

/-- **Target 77, any run of adds.** Starting from a pool with a positive faction reserve, after
    `n` successful adds the price is never higher, and it is lower by at most n / reserve_faction
    of the starting pool: less than one raw unit of quote (spread over the starting faction
    reserve) per add. Adds cannot be used to walk the price up at all. -/
theorem add_chain_price (fia : Bool) (n : Nat) (p q : state.pool.PoolState)
    (hc : AddChain fia n p q) (hp : 0 < fres fia p) :
    price fia q ≤ price fia p ∧ price fia p - price fia q ≤ (n : ℚ) / (fres fia p : ℚ) ∧
    fres fia p ≤ fres fia q := by
  induction hc with
  | nil p => simp
  | cons n p q r _ hs ih =>
    obtain ⟨i1, i2, i3⟩ := ih hp
    obtain ⟨ctx, ctx', fa, mq, h, rfl, rfl, hf⟩ := hs
    obtain ⟨fia', Q, hf', -, hq0, -, ef, -, -, -, s1, s2⟩ := add_price_step ctx ctx' fa mq h
    have : fia' = fia := by rw [hf] at hf'; simpa using hf'.symm
    subst this
    set a := fres fia' ctx.accounts.pool.data
    set b := qres fia' ctx.accounts.pool.data
    set a' := fres fia' ctx'.accounts.pool.data
    set b' := qres fia' ctx'.accounts.pool.data
    have ha : (0 : ℚ) < a := by exact_mod_cast hq0
    have na' : 0 < a' := by omega
    have ha' : (0 : ℚ) < a' := by exact_mod_cast na'
    have hp' : (0 : ℚ) < fres fia' p := by exact_mod_cast hp
    have nle : fres fia' p ≤ a' := by omega
    have le_a' : (fres fia' p : ℚ) ≤ a' := by exact_mod_cast nle
    have c1 : (b' : ℚ) * a ≤ b * a' := by exact_mod_cast s1
    have c2 : (b : ℚ) * a' < (b' + 1) * a := by exact_mod_cast s2
    -- price r ≤ price q
    have d1 : (b' : ℚ) / a' ≤ b / a := by rw [div_le_div_iff₀ ha' ha]; linarith
    -- price q < price r + 1 / a'
    have d2 : (b : ℚ) / a < b' / a' + 1 / a' := by
      rw [← add_div, div_lt_div_iff₀ ha ha']; linarith
    have d3 : (1 : ℚ) / a' ≤ 1 / fres fia' p := one_div_le_one_div_of_le hp' le_a'
    refine ⟨le_trans d1 i1, ?_, by omega⟩
    simp only [price] at *
    push_cast
    rw [add_div]
    linarith

end FffProofs.Amm
