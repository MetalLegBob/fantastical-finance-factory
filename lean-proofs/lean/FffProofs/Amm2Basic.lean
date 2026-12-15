/- AMM batch 2, handler-level targets that need no token ledger:
   * 80: `locked` is false after every successful AMM instruction (and so at every boundary).
   * 79: a remove moves exactly floor(reserve × share / 10000) per side, both > 0, ≥ 1000 left.
   * 78: an add never lowers k; a remove is proportional to within one raw unit; removes alone
     can never take a side below 1000.
   * 19 (handler level): two swaps a then b pay out no more than one swap of a + b.

   Named assumptions (stated as hypotheses where used, never as axioms):
   * INIT-ZERO: Anchor's `init` gives `initialize_pool` a freshly created zero-filled account, so
     `locked` is false on entry (the handler itself never writes `locked`; `init_ok_inv`).
     -/
import FffProofs.AmmReserves
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm

/-! ## Fields an instruction keeps, and the lock (target 80) -/

/-- `q` is `p` with only the reserves and the lock changed. -/
def SameKeys (p q : state.pool.PoolState) : Prop :=
  q = { p with reserve_a := q.reserve_a, reserve_b := q.reserve_b, locked := q.locked }

theorem astep_same_keys (p q : state.pool.PoolState) (hs : AStep p q) :
    SameKeys p q ∧ q.locked = false := by
  cases hs with
  | swap ctx ctx' amt mo dir h =>
    cases dir with
    | AtoB =>
      obtain ⟨_e, _o, _ra, _rb, -, -, -, -, -, -, -, -, hd, -⟩ := swap_ok_inv_atob ctx ctx' amt mo h
      rw [hd]; exact ⟨rfl, rfl⟩
    | BtoA =>
      obtain ⟨_e, _o, _rb, _ra, -, -, -, -, -, -, -, -, hd, -⟩ := swap_ok_inv_btoa ctx ctx' amt mo h
      rw [hd]; exact ⟨rfl, rfl⟩
  | add ctx ctx' fa mq h =>
    obtain ⟨_ep, _db, _sl, _cfg, _rest, _fia, _q, _ra, _rb, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, hd, -⟩ := add_ok_inv ctx ctx' fa mq h
    rw [hd]; exact ⟨rfl, rfl⟩
  | remove ctx ctx' sh h =>
    obtain ⟨_ep, _db, _sl, _cfg, _rest, _x, _y, _ra, _rb, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, hd, -⟩ := remove_ok_inv ctx ctx' sh h
    rw [hd]; exact ⟨rfl, rfl⟩

theorem same_keys_trans (p q r : state.pool.PoolState) (h1 : SameKeys p q) (h2 : SameKeys q r) :
    SameKeys p r := by
  unfold SameKeys at *; rw [h2]; conv_lhs => rw [h1]

/-- A pool record a successful `initialize_pool` wrote on a fresh account (INIT-ZERO). -/
def InitializedFresh (p : state.pool.PoolState) : Prop :=
  ∃ (ctx ctx' : InitCtx) (fee : U16) (a b : U64),
    ctx.accounts.pool.data.locked = false ∧
    instructions.initialize_pool.handler ctx fee a b = ok (.Ok (), ctx') ∧
    ctx'.accounts.pool.data = p

theorem init_keeps_lock (ctx ctx' : InitCtx) (fee : U16) (a b : U64)
    (h : instructions.initialize_pool.handler ctx fee a b = ok (.Ok (), ctx')) :
    ctx'.accounts.pool.data.locked = ctx.accounts.pool.data.locked := by
  obtain ⟨_pt, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := init_ok_inv ctx ctx' fee a b h
  rw [hd]

/-- **Target 80.** From a fresh `initialize_pool` (INIT-ZERO), every pool record reached by any
    sequence of successful swaps, adds and removes has `locked = false`. Each of the three writes
    `locked = false` whatever it started from (`astep_same_keys`); a failed instruction reverts,
    so these are all the states seen at instruction boundaries. -/
theorem locked_false_forever (p q : state.pool.PoolState) (hi : InitializedFresh p)
    (hr : Relation.ReflTransGen AStep p q) : q.locked = false := by
  induction hr with
  | refl =>
    obtain ⟨ctx, ctx', fee, a, b, h0, h, rfl⟩ := hi
    rw [init_keeps_lock ctx ctx' fee a b h, h0]
  | tail _ hs _ => exact (astep_same_keys _ _ hs).2

/-! ## Target 79: a remove's exact amounts -/

/-- **Target 79.** A successful remove takes exactly x = floor(reserve_a × share / 10000) and
    y = floor(reserve_b × share / 10000), both > 0 (two-sided), share in 1..9999, and leaves
    reserve − x ≥ 1000 and reserve − y ≥ 1000. The two vault payouts carry exactly x and y
    (`remove_ok_inv`, legs A and B). -/
theorem remove_exact (ctx ctx' : RemoveCtx) (sh : U16)
    (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx')) :
    ∃ x y : U64,
      instructions.remove_liquidity_double_sided.compute_remove_amounts
        ctx.accounts.pool.data.reserve_a ctx.accounts.pool.data.reserve_b sh = ok (.Ok (x, y)) ∧
      1 ≤ sh.val ∧ sh.val ≤ 9999 ∧
      x.val = ctx.accounts.pool.data.reserve_a.val * sh.val / 10000 ∧
      y.val = ctx.accounts.pool.data.reserve_b.val * sh.val / 10000 ∧
      0 < x.val ∧ 0 < y.val ∧
      ctx'.accounts.pool.data.reserve_a.val = ctx.accounts.pool.data.reserve_a.val - x.val ∧
      ctx'.accounts.pool.data.reserve_b.val = ctx.accounts.pool.data.reserve_b.val - y.val ∧
      1000 ≤ ctx'.accounts.pool.data.reserve_a.val ∧ 1000 ≤ ctx'.accounts.pool.data.reserve_b.val := by
  obtain ⟨_ep, _db, _sl, _cfg, _rest, x, y, ra', rb', -, -, -, -, -, -, -, -, -, -, -, hc, hsa, hsb,
    hd, -⟩ := remove_ok_inv ctx ctx' sh h
  obtain ⟨s1, s2, ex, ey, px, py, -, -, f1, f2⟩ := compute_remove_ok _ _ sh x y hc
  obtain ⟨-, e1⟩ := U64.checked_sub_some _ _ _ hsa
  obtain ⟨-, e2⟩ := U64.checked_sub_some _ _ _ hsb
  refine ⟨x, y, hc, s1, s2, ex, ey, px, py, ?_, ?_, ?_, ?_⟩ <;> rw [hd] <;> simp only <;> omega

/-! ## Target 78 -/

/-- **Target 78 (add).** A successful add never lowers either reserve, so it never lowers
    k = reserve_a × reserve_b. The faction side grows by exactly `faction_amount` > 0. -/
theorem add_never_lowers_k (ctx ctx' : AddCtx) (fa mq : U64)
    (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx')) :
    ctx.accounts.pool.data.reserve_a.val ≤ ctx'.accounts.pool.data.reserve_a.val ∧
    ctx.accounts.pool.data.reserve_b.val ≤ ctx'.accounts.pool.data.reserve_b.val ∧
    ctx.accounts.pool.data.reserve_a.val * ctx.accounts.pool.data.reserve_b.val ≤
      ctx'.accounts.pool.data.reserve_a.val * ctx'.accounts.pool.data.reserve_b.val := by
  obtain ⟨_ep, _db, _sl, _cfg, _rest, fia, q, ra', rb', -, -, -, -, -, -, -, -, -, -, -, -, -,
    hadds, hd, -⟩ := add_ok_inv ctx ctx' fa mq h
  have key : ctx.accounts.pool.data.reserve_a.val ≤ ra'.val ∧
      ctx.accounts.pool.data.reserve_b.val ≤ rb'.val := by
    cases fia with
    | true =>
      obtain ⟨h1, h2⟩ := hadds
      have := U64.checked_add_some _ _ _ h1; have := U64.checked_add_some _ _ _ h2; omega
    | false =>
      obtain ⟨h1, h2⟩ := hadds
      have := U64.checked_add_some _ _ _ h1; have := U64.checked_add_some _ _ _ h2; omega
  rw [hd]; simp only
  exact ⟨key.1, key.2, Nat.mul_le_mul key.1 key.2⟩

/-- **Target 78 (remove, proportional).** Each side's payout is the exact share rounded down
    (short by less than one raw unit), and the two payouts are in the pool's ratio to within one
    raw unit: x·rb < (y + 1)·ra and y·ra < (x + 1)·rb. -/
theorem remove_proportional (ctx ctx' : RemoveCtx) (sh : U16)
    (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx')) :
    ∃ x y : U64,
      instructions.remove_liquidity_double_sided.compute_remove_amounts
        ctx.accounts.pool.data.reserve_a ctx.accounts.pool.data.reserve_b sh = ok (.Ok (x, y)) ∧
      x.val * 10000 ≤ ctx.accounts.pool.data.reserve_a.val * sh.val ∧
      ctx.accounts.pool.data.reserve_a.val * sh.val < (x.val + 1) * 10000 ∧
      y.val * 10000 ≤ ctx.accounts.pool.data.reserve_b.val * sh.val ∧
      ctx.accounts.pool.data.reserve_b.val * sh.val < (y.val + 1) * 10000 ∧
      x.val * ctx.accounts.pool.data.reserve_b.val <
        (y.val + 1) * ctx.accounts.pool.data.reserve_a.val ∧
      y.val * ctx.accounts.pool.data.reserve_a.val <
        (x.val + 1) * ctx.accounts.pool.data.reserve_b.val := by
  obtain ⟨_ep, _db, _sl, _cfg, _rest, x, y, _ra', _rb', -, -, -, -, -, -, -, -, -, -, -, hc, -, -,
    -, -⟩ := remove_ok_inv ctx ctx' sh h
  obtain ⟨-, -, ex, ey, -, -, lx, ly, f1, f2⟩ := compute_remove_ok _ _ sh x y hc
  set ra := ctx.accounts.pool.data.reserve_a.val
  set rb := ctx.accounts.pool.data.reserve_b.val
  set s := sh.val
  have a1 : x.val * 10000 ≤ ra * s := by rw [ex]; exact Nat.div_mul_le_self _ _
  have a2 : ra * s < (x.val + 1) * 10000 := by rw [ex]; generalize ra * s = m; omega
  have b1 : y.val * 10000 ≤ rb * s := by rw [ey]; exact Nat.div_mul_le_self _ _
  have b2 : rb * s < (y.val + 1) * 10000 := by rw [ey]; generalize rb * s = m; omega
  have hra : 0 < ra := by omega
  have hrb : 0 < rb := by omega
  refine ⟨x, y, hc, a1, a2, b1, b2, ?_, ?_⟩
  · -- 10000·x·rb ≤ ra·s·rb < 10000·(y+1)·ra
    have c1 : x.val * 10000 * rb ≤ ra * s * rb := Nat.mul_le_mul_right _ a1
    have c2 : rb * s * ra < (y.val + 1) * 10000 * ra := Nat.mul_lt_mul_of_pos_right b2 hra
    have : x.val * rb * 10000 < (y.val + 1) * ra * 10000 := by
      calc x.val * rb * 10000 = x.val * 10000 * rb := by ring
        _ ≤ ra * s * rb := c1
        _ = rb * s * ra := by ring
        _ < (y.val + 1) * 10000 * ra := c2
        _ = (y.val + 1) * ra * 10000 := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  · have c1 : y.val * 10000 * ra ≤ rb * s * ra := Nat.mul_le_mul_right _ b1
    have c2 : ra * s * rb < (x.val + 1) * 10000 * rb := Nat.mul_lt_mul_of_pos_right a2 hrb
    have : y.val * ra * 10000 < (x.val + 1) * rb * 10000 := by
      calc y.val * ra * 10000 = y.val * 10000 * ra := by ring
        _ ≤ rb * s * ra := c1
        _ = ra * s * rb := by ring
        _ < (x.val + 1) * 10000 * rb := c2
        _ = (x.val + 1) * rb * 10000 := by ring
    exact Nat.lt_of_mul_lt_mul_right this

/-- One successful remove on a pool record. -/
inductive RStep : state.pool.PoolState → state.pool.PoolState → Prop
  | remove (ctx ctx' : RemoveCtx) (sh : U16)
      (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx')) :
      RStep ctx.accounts.pool.data ctx'.accounts.pool.data

/-- **Target 78 (no sequence of removes empties a pool).** From ANY pool record, after one or
    more successful removes both reserves are ≥ 1000. With other instructions interleaved,
    `reserves_pos_forever` (target 17) still gives both > 0. -/
theorem removes_never_empty (p q : state.pool.PoolState) (hr : Relation.TransGen RStep p q) :
    1000 ≤ q.reserve_a.val ∧ 1000 ≤ q.reserve_b.val := by
  induction hr with
  | single hs => cases hs with | remove ctx ctx' sh h => exact remove_leaves_dust_floor ctx ctx' sh h
  | tail _ hs _ => cases hs with | remove ctx ctx' sh h => exact remove_leaves_dust_floor ctx ctx' sh h

/-! ## Target 19 at handler level -/

/-- **Target 19 (handler level), A→B.** Swap `a` then, on the resulting pool, swap `b` (both
    successful, same direction); compare with one successful swap of `c = a + b` from the
    starting pool. The split pays out no more: the pool keeps at least as much B
    (reserve_b after the two ≥ reserve_b after the one), and both end with the same reserve_a. -/
theorem split_swap_handler_atob (c1 c1' c2 c2' cc cc' : SwapCtx) (a b c m1 m2 mc : U64)
    (h1 : instructions.swap_sol_pool.handler c1 a .AtoB m1 = ok (.Ok (), c1'))
    (h2 : instructions.swap_sol_pool.handler c2 b .AtoB m2 = ok (.Ok (), c2'))
    (hc : instructions.swap_sol_pool.handler cc c .AtoB mc = ok (.Ok (), cc'))
    (hchain : c2.accounts.pool.data = c1'.accounts.pool.data)
    (hsame : cc.accounts.pool.data = c1.accounts.pool.data)
    (habc : c.val = a.val + b.val) :
    cc'.accounts.pool.data.reserve_b.val ≤ c2'.accounts.pool.data.reserve_b.val ∧
    cc'.accounts.pool.data.reserve_a.val = c2'.accounts.pool.data.reserve_a.val := by
  obtain ⟨ea, oa, ra1, rb1, -, -, -, hea, hoa, -, hadd1, hsub1, hd1, -⟩ :=
    swap_ok_inv_atob c1 c1' a m1 h1
  obtain ⟨eb, ob, ra2, rb2, -, -, -, heb, hob, -, hadd2, hsub2, hd2, -⟩ :=
    swap_ok_inv_atob c2 c2' b m2 h2
  obtain ⟨ec, oc, rac, rbc, -, -, -, hec, hoc, -, haddc, hsubc, hdc, -⟩ :=
    swap_ok_inv_atob cc cc' c mc hc
  rw [hchain, hd1] at heb hob hadd2 hsub2
  simp only at heb hob hadd2 hsub2
  rw [hsame] at hec hoc haddc hsubc
  rw [effective_input_same] at hea heb hec
  rw [swap_output_same] at hoa hob hoc
  have i1 := U64.checked_add_some _ _ _ hadd1
  obtain ⟨-, j1⟩ := U64.checked_sub_some _ _ _ hsub1
  have i2 := U64.checked_add_some _ _ _ hadd2
  obtain ⟨-, j2⟩ := U64.checked_sub_some _ _ _ hsub2
  have ic := U64.checked_add_some _ _ _ haddc
  obtain ⟨lc, jc⟩ := U64.checked_sub_some _ _ _ hsubc
  have key := FffProofs.split_swap_no_better a b c _ _ _ habc ea oa hea hoa ra1 rb1 i1 j1
    eb ob heb hob ec oc hec hoc
  rw [hd2, hdc]; simp only
  constructor <;> omega

/-- **Target 19 (handler level), B→A.** As above with the sides swapped. -/
theorem split_swap_handler_btoa (c1 c1' c2 c2' cc cc' : SwapCtx) (a b c m1 m2 mc : U64)
    (h1 : instructions.swap_sol_pool.handler c1 a .BtoA m1 = ok (.Ok (), c1'))
    (h2 : instructions.swap_sol_pool.handler c2 b .BtoA m2 = ok (.Ok (), c2'))
    (hc : instructions.swap_sol_pool.handler cc c .BtoA mc = ok (.Ok (), cc'))
    (hchain : c2.accounts.pool.data = c1'.accounts.pool.data)
    (hsame : cc.accounts.pool.data = c1.accounts.pool.data)
    (habc : c.val = a.val + b.val) :
    cc'.accounts.pool.data.reserve_a.val ≤ c2'.accounts.pool.data.reserve_a.val ∧
    cc'.accounts.pool.data.reserve_b.val = c2'.accounts.pool.data.reserve_b.val := by
  obtain ⟨ea, oa, rb1, ra1, -, -, -, hea, hoa, -, hadd1, hsub1, hd1, -⟩ :=
    swap_ok_inv_btoa c1 c1' a m1 h1
  obtain ⟨eb, ob, rb2, ra2, -, -, -, heb, hob, -, hadd2, hsub2, hd2, -⟩ :=
    swap_ok_inv_btoa c2 c2' b m2 h2
  obtain ⟨ec, oc, rbc, rac, -, -, -, hec, hoc, -, haddc, hsubc, hdc, -⟩ :=
    swap_ok_inv_btoa cc cc' c mc hc
  rw [hchain, hd1] at heb hob hadd2 hsub2
  simp only at heb hob hadd2 hsub2
  rw [hsame] at hec hoc haddc hsubc
  rw [effective_input_same] at hea heb hec
  rw [swap_output_same] at hoa hob hoc
  have i1 := U64.checked_add_some _ _ _ hadd1
  obtain ⟨-, j1⟩ := U64.checked_sub_some _ _ _ hsub1
  have i2 := U64.checked_add_some _ _ _ hadd2
  obtain ⟨-, j2⟩ := U64.checked_sub_some _ _ _ hsub2
  have ic := U64.checked_add_some _ _ _ haddc
  obtain ⟨lc, jc⟩ := U64.checked_sub_some _ _ _ hsubc
  have key := FffProofs.split_swap_no_better a b c _ _ _ habc ea oa hea hoa rb1 ra1 i1 j1
    eb ob heb hob ec oc hec hoc
  rw [hd2, hdc]; simp only
  constructor <;> omega

end FffProofs.Amm
