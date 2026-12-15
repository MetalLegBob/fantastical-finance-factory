/- Target 17 at handler level: once `initialize_pool` succeeds, both reserves stay > 0 under
   ANY sequence of successful `swap_sol_pool` / `add_liquidity_double_sided` /
   `remove_liquidity_double_sided` runs on that pool. Target 76 (handler half): the swap's
   `reserve_in.checked_add(amount_in)` (swap_sol_pool.rs) fails exactly when the sum exceeds
   u64::MAX, and then the handler never returns `Ok`.

   Scope: these four handlers are the only live AMM instructions that write `PoolState`
   (`initialize_admin`, `transfer_admin`, `burn_admin` touch only `AdminConfig`; checked against
   programs/amm/src/instructions/ at 09fa2c6fc). Anchor's account constraints are not modelled,
   so a step may start from ANY pool record with positive reserves: a stronger statement. -/
import FffProofs.AmmHandlers
import FffProofs.AmmMore
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm

/-- The AMM's `calculate_swap_output` is the same function as the one target 16/17's helper
    proofs are about (`FffPure`: the same file, pinned twice with the same hash). -/
theorem swap_output_same :
    helpers.math.calculate_swap_output = fff_pure.amm_math.calculate_swap_output := by
  funext a b c; rfl

theorem effective_input_same :
    helpers.math.calculate_effective_input = fff_pure.amm_math.calculate_effective_input := by
  funext a b; rfl

theorem verify_k_same :
    helpers.math.verify_k_invariant = fff_pure.amm_math.verify_k_invariant := by
  funext a b c d; rfl

theorem amm_try_from_eq (x : U128) (h : x.val ≤ U64.max) :
    fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x =
      ok (.Ok (UScalar.cast .U64 x)) :=
  FffProofs.try_from_eq_of_le x h

/-- Both reserves are positive. -/
def ReservesPos (p : state.pool.PoolState) : Prop := 0 < p.reserve_a.val ∧ 0 < p.reserve_b.val

/-- One successful live instruction on one pool: the pool record before and after. -/
inductive AStep : state.pool.PoolState → state.pool.PoolState → Prop
  | swap (ctx ctx' : SwapCtx) (amt mo : U64) (dir : instructions.swap_sol_pool.SwapDirection)
      (h : instructions.swap_sol_pool.handler ctx amt dir mo = ok (.Ok (), ctx')) :
      AStep ctx.accounts.pool.data ctx'.accounts.pool.data
  | add (ctx ctx' : AddCtx) (fa mq : U64)
      (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx')) :
      AStep ctx.accounts.pool.data ctx'.accounts.pool.data
  | remove (ctx ctx' : RemoveCtx) (sh : U16)
      (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx')) :
      AStep ctx.accounts.pool.data ctx'.accounts.pool.data

/-- A pool record some successful `initialize_pool` wrote. -/
def Initialized (p : state.pool.PoolState) : Prop :=
  ∃ (ctx ctx' : InitCtx) (fee : U16) (a b : U64),
    instructions.initialize_pool.handler ctx fee a b = ok (.Ok (), ctx') ∧
    ctx'.accounts.pool.data = p

theorem init_reserves_pos (p : state.pool.PoolState) (hi : Initialized p) : ReservesPos p := by
  obtain ⟨ctx, ctx', fee, a, b, h, rfl⟩ := hi
  obtain ⟨_pt, -, -, ha, hb, -, -, -, -, -, -, -, -, hd, -⟩ := init_ok_inv ctx ctx' fee a b h
  rw [hd]; exact ⟨ha, hb⟩

theorem swap_keeps_pos (ctx ctx' : SwapCtx) (amt mo : U64)
    (dir : instructions.swap_sol_pool.SwapDirection)
    (h : instructions.swap_sol_pool.handler ctx amt dir mo = ok (.Ok (), ctx'))
    (hp : ReservesPos ctx.accounts.pool.data) : ReservesPos ctx'.accounts.pool.data := by
  obtain ⟨hpa, hpb⟩ := hp
  cases dir with
  | AtoB =>
    obtain ⟨eff, out, ra', rb', ha, -, -, -, ho, -, hadd, hsub, hd, -⟩ :=
      swap_ok_inv_atob ctx ctx' amt mo h
    have hlt := FffProofs.output_lt_reserve _ _ eff out hpa hpb (by rw [← swap_output_same]; exact ho)
    have e1 := U64.checked_add_some _ _ _ hadd
    obtain ⟨-, e2⟩ := U64.checked_sub_some _ _ _ hsub
    rw [hd]; simp only [ReservesPos]; omega
  | BtoA =>
    obtain ⟨eff, out, rb', ra', ha, -, -, -, ho, -, hadd, hsub, hd, -⟩ :=
      swap_ok_inv_btoa ctx ctx' amt mo h
    have hlt := FffProofs.output_lt_reserve _ _ eff out hpb hpa (by rw [← swap_output_same]; exact ho)
    have e1 := U64.checked_add_some _ _ _ hadd
    obtain ⟨-, e2⟩ := U64.checked_sub_some _ _ _ hsub
    rw [hd]; simp only [ReservesPos]; omega

theorem add_keeps_pos (ctx ctx' : AddCtx) (fa mq : U64)
    (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx'))
    (hp : ReservesPos ctx.accounts.pool.data) : ReservesPos ctx'.accounts.pool.data := by
  obtain ⟨hpa, hpb⟩ := hp
  obtain ⟨_ep, _db, _sl, _cfg, _rest, fia, q, ra', rb', -, -, -, -, -, -, -, -, -, -, -, -, -, hadds, hd, -⟩ :=
    add_ok_inv ctx ctx' fa mq h
  rw [hd]; simp only [ReservesPos]
  cases fia with
  | true =>
    obtain ⟨h1, h2⟩ := hadds
    have := U64.checked_add_some _ _ _ h1; have := U64.checked_add_some _ _ _ h2; omega
  | false =>
    obtain ⟨h1, h2⟩ := hadds
    have := U64.checked_add_some _ _ _ h1; have := U64.checked_add_some _ _ _ h2; omega

/-- Remove never needs the precondition: it leaves at least 1000 of each side (the dust floor). -/
theorem remove_leaves_dust_floor (ctx ctx' : RemoveCtx) (sh : U16)
    (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx')) :
    1000 ≤ ctx'.accounts.pool.data.reserve_a.val ∧ 1000 ≤ ctx'.accounts.pool.data.reserve_b.val := by
  obtain ⟨_ep, _db, _sl, _cfg, _rest, x, y, ra', rb', -, -, -, -, -, -, -, -, -, -, -, hc, hsa, hsb, hd, -⟩ :=
    remove_ok_inv ctx ctx' sh h
  obtain ⟨-, -, -, -, -, -, -, -, f1, f2⟩ := compute_remove_ok _ _ sh x y hc
  obtain ⟨-, e1⟩ := U64.checked_sub_some _ _ _ hsa
  obtain ⟨-, e2⟩ := U64.checked_sub_some _ _ _ hsb
  rw [hd]; simp only; omega

theorem astep_keeps_pos (p q : state.pool.PoolState) (hs : AStep p q) (hp : ReservesPos p) :
    ReservesPos q := by
  cases hs with
  | swap ctx ctx' amt mo dir h => exact swap_keeps_pos ctx ctx' amt mo dir h hp
  | add ctx ctx' fa mq h => exact add_keeps_pos ctx ctx' fa mq h hp
  | remove ctx ctx' sh h =>
    have := remove_leaves_dust_floor ctx ctx' sh h
    exact ⟨by omega, by omega⟩

/-- **Target 17 (handler level).** After a successful `initialize_pool`, every pool record
    reachable by any sequence of successful swaps, adds and removes has both reserves > 0. -/
theorem reserves_pos_forever (p q : state.pool.PoolState) (hi : Initialized p)
    (hr : Relation.ReflTransGen AStep p q) : ReservesPos q := by
  induction hr with
  | refl => exact init_reserves_pos p hi
  | tail _ hs ih => exact astep_keeps_pos _ _ hs ih

/-! ## Target 76, handler half: the swap's `reserve_in + amount_in` -/

/-- The checked add fails exactly when the sum does not fit in a u64. -/
theorem checked_add_none_iff (x y : U64) :
    U64.checked_add x y = none ↔ U64.max < x.val + y.val := by
  constructor
  · exact U64.checked_add_none x y
  · intro hov
    cases hc : U64.checked_add x y with
    | none => rfl
    | some z =>
      have e := U64.checked_add_some _ _ _ hc; have hm := z.hmax
      rw [U64.max_eq] at hov; simp only [UScalarTy.numBits] at hm; omega

/-- A successful A→B swap wrote reserve_a = old reserve_a + amount_in exactly (the full input,
    fee included), which therefore fit in a u64. -/
theorem swap_atob_reserve_in (ctx ctx' : SwapCtx) (amt mo : U64)
    (h : instructions.swap_sol_pool.handler ctx amt .AtoB mo = ok (.Ok (), ctx')) :
    ctx'.accounts.pool.data.reserve_a.val = ctx.accounts.pool.data.reserve_a.val + amt.val ∧
    ctx.accounts.pool.data.reserve_a.val + amt.val ≤ U64.max := by
  obtain ⟨_e, _o, ra', _rb, -, -, -, -, -, -, hadd, -, hd, -⟩ := swap_ok_inv_atob ctx ctx' amt mo h
  have e := U64.checked_add_some _ _ _ hadd
  have hm := ra'.hmax
  rw [hd]; rw [U64.max_eq]; simp only [UScalarTy.numBits] at hm; exact ⟨e, by omega⟩

theorem swap_btoa_reserve_in (ctx ctx' : SwapCtx) (amt mo : U64)
    (h : instructions.swap_sol_pool.handler ctx amt .BtoA mo = ok (.Ok (), ctx')) :
    ctx'.accounts.pool.data.reserve_b.val = ctx.accounts.pool.data.reserve_b.val + amt.val ∧
    ctx.accounts.pool.data.reserve_b.val + amt.val ≤ U64.max := by
  obtain ⟨_e, _o, rb', _ra, -, -, -, -, -, -, hadd, -, hd, -⟩ := swap_ok_inv_btoa ctx ctx' amt mo h
  have e := U64.checked_add_some _ _ _ hadd
  have hm := rb'.hmax
  rw [hd]; rw [U64.max_eq]; simp only [UScalarTy.numBits] at hm; exact ⟨e, by omega⟩

/-- **Target 76 (handler half).** If reserve_in + amount_in exceeds u64::MAX, the swap never
    returns `Ok` (whatever else holds): the overflow is refused, never wrapped. -/
theorem swap_overflow_refused (ctx ctx' : SwapCtx) (amt mo : U64)
    (dir : instructions.swap_sol_pool.SwapDirection)
    (hov : U64.max < (match dir with
      | .AtoB => ctx.accounts.pool.data.reserve_a.val
      | .BtoA => ctx.accounts.pool.data.reserve_b.val) + amt.val) :
    instructions.swap_sol_pool.handler ctx amt dir mo ≠ ok (.Ok (), ctx') := by
  intro h
  cases dir with
  | AtoB => have := (swap_atob_reserve_in ctx ctx' amt mo h).2; simp at hov; omega
  | BtoA => have := (swap_btoa_reserve_in ctx ctx' amt mo h).2; simp at hov; omega

end FffProofs.Amm
