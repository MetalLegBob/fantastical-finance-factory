/- Shared lemmas and the simp set for the AMM handler proofs (`FffAmm`). -/
import FffAmm.Funs
import FffProofs.AmmK
import FffProofs.AmmSimpAttr
open Aeneas Aeneas.Std Result fff_amm
namespace FffProofs.Amm

theorem bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

/-- The Token-2022 program id, as the stand-in fill A11 spells it. -/
def T22ID : anchor_lang.Pubkey := Array.make 32#usize [6#u8, 221#u8, 246#u8, 225#u8, 238#u8, 117#u8,
  143#u8, 222#u8, 24#u8, 66#u8, 93#u8, 188#u8, 228#u8, 108#u8, 205#u8, 218#u8, 182#u8, 26#u8, 252#u8,
  77#u8, 131#u8, 185#u8, 13#u8, 39#u8, 254#u8, 189#u8, 249#u8, 40#u8, 216#u8, 161#u8, 139#u8, 252#u8]

@[simp] theorem t22_id_eq : anchor_spl.token_2022.ID = ok T22ID := rfl

/-- The pool PDA's signer seeds, exactly as `swap_sol_pool.rs` and
    `remove_liquidity_double_sided.rs` build them:
    `&[&[POOL_SEED, mint_a.to_bytes(), mint_b.to_bytes(), &[pool.bump]]]`. -/
def poolSeeds (mint_a mint_b : anchor_lang.Pubkey) (bump : U8) : Slice (Slice (Slice U8)) :=
  (Array.make 1#usize [(Array.make 4#usize [constants.POOL_SEED, Array.to_slice mint_a,
    Array.to_slice mint_b, (Array.make 1#usize [bump]).to_slice]).to_slice]).to_slice

@[simp] theorem poolSeeds_fold (mint_a mint_b : anchor_lang.Pubkey) (bump : U8) :
    (Array.make 1#usize [(Array.make 4#usize [constants.POOL_SEED, Array.to_slice mint_a,
      Array.to_slice mint_b, (Array.make 1#usize [bump]).to_slice]).to_slice]).to_slice =
    poolSeeds mint_a mint_b bump := rfl

theorem U64.checked_sub_some (x y z : U64) (h : U64.checked_sub x y = some z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have := U64.checked_sub_bv_spec x y
  rw [h] at this; exact ⟨this.1, this.2.1⟩

theorem U64.checked_sub_none (x y : U64) (h : U64.checked_sub x y = none) :
    x.val < y.val := by
  have := U64.checked_sub_bv_spec x y
  rw [h] at this; exact this

theorem U64.checked_add_some (x y z : U64) (h : U64.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  rw [h] at this; exact this.2.1

theorem U64.checked_add_of_le (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z, U64.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem U64.checked_add_none (x y : U64) (h : U64.checked_add x y = none) :
    U64.max < x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  rw [h] at this; exact this

attribute [amm_unfold] lift
attribute [amm_unfold] anchor_spl.token_interface.MintAccount.key
attribute [amm_unfold] anchor_spl.token_interface.MintAccount.to_account_info
attribute [amm_unfold] anchor_lang.accounts_regionfree.InterfaceData.impl.key
attribute [amm_unfold] anchor_lang.accounts_regionfree.InterfaceData.to_account_info
attribute [amm_unfold] anchor_spl.token_interface.TokenAccountAccount.to_account_info
attribute [amm_unfold] anchor_spl.token_interface.TokenAccountAccount.key
attribute [amm_unfold] anchor_lang.SignerData.to_account_info
attribute [amm_unfold] anchor_lang.SignerData.key
attribute [amm_unfold] anchor_lang.AccountInfoData.impl.key
attribute [amm_unfold] anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut
attribute [amm_unfold] anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref
attribute [amm_unfold] anchor_lang.accounts_regionfree.Account.to_account_info
attribute [amm_unfold] anchor_lang.accounts_regionfree.Account.key
attribute [amm_unfold] anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
attribute [amm_unfold] anchor_lang.Pubkey.to_bytes
attribute [amm_unfold] anchor_lang.OwnerRef.Insts.CoreCmpPartialEqSharedAPubkey.eq
attribute [amm_unfold] anchor_lang.DataBorrow.Insts.CoreOpsTry_traitTry.branch
attribute [amm_unfold] core.cmp.PartialOrd.lt.trait_default
attribute [amm_unfold] core.cmp.PartialOrd.lt.default
attribute [amm_unfold] core.cmp.PartialOrd.lt_body
attribute [amm_unfold] core.cmp.PartialEq.ne.trait_default
attribute [amm_unfold] core.cmp.PartialEq.ne.default
attribute [amm_unfold] core.result.Result.map_err
attribute [amm_unfold] core.option.Option.ok_or
attribute [amm_unfold] core.result.Result.Insts.CoreOpsTry.branch
attribute [amm_unfold] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
attribute [amm_unfold] instructions.add_liquidity_double_sided.compute_quote_side.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorAmmError.call_once
attribute [amm_unfold] instructions.add_liquidity_double_sided.handler.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
attribute [amm_unfold] instructions.add_liquidity_double_sided.handler.closure_1.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.add_liquidity_double_sided.handler.closure_2.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.initialize_pool.handler.closure.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.initialize_pool.handler.closure_1.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.remove_liquidity_double_sided.compute_remove_amounts.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorAmmError.call_once
attribute [amm_unfold] instructions.remove_liquidity_double_sided.compute_remove_amounts.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorAmmError.call_once
attribute [amm_unfold] instructions.remove_liquidity_double_sided.handler.closure.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.remove_liquidity_double_sided.handler.closure_1.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.remove_liquidity_double_sided.handler.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
attribute [amm_unfold] instructions.swap_sol_pool.handler.closure.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.swap_sol_pool.handler.closure_1.Insts.CoreOpsFunctionFnOnceTupleMintPolicyViolationError.call_once
attribute [amm_unfold] instructions.swap_sol_pool.handler.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once
attribute [amm_unfold] instructions.swap_sol_pool.is_t22
attribute [amm_unfold] instructions.remove_liquidity_double_sided.is_t22
attribute [amm_unfold] instructions.add_liquidity_double_sided.is_t22
attribute [amm_unfold] instructions.add_liquidity_double_sided.oriented_reserves
attribute [amm_unfold] core.ops.range.RangeInclusive.new
attribute [amm_unfold] core.ops.range.RangeInclusive.contains
attribute [amm_unfold] core.cmp.PartialOrdU16
attribute [amm_unfold] core.cmp.impls.PartialOrdU16.le
attribute [amm_unfold] core.cmp.impls.PartialOrdU16.lt
attribute [amm_unfold] anchor_lang.error.Error.Insts.CoreConvertFromAmmError.from

set_option hygiene false in
/- Unfolds the `amm_unfold` set in `h`, rewriting with every hypothesis in context (the cased
   results of the opaque calls). -/
macro "amm_simp" : tactic => `(tactic| simp [*, amm_unfold] at h)

/- The same, on the goal (used by the non-vacuity witnesses). -/
macro "amm_eval" : tactic => `(tactic| simp [*, amm_unfold])

set_option hygiene false in
/- Closes a conjunct that `cases h : e` either left as `e = v` (use the hypothesis) or already
   generalised to `v = v` (rfl). -/
macro "pick " t:term : tactic => `(tactic| first | exact $t | rfl)

/-! ## The three `pubkey!` constants the handlers read, decoded

The fill A9 base58-decodes each literal; these say what it gives. The byte lists were computed
independently (a separate base58 decoder) and checked here by evaluation, so they also
cross-check A9. -/

/-- `constants::epoch_program_id()` = `4Heqc8QEjJCspHR8y96wgZBnBfbe3Qb8N6JBZMQt9iw2`. -/
def EPOCH_ID : anchor_lang.Pubkey := Array.make 32#usize [48#u8, 215#u8, 35#u8, 39#u8, 92#u8, 255#u8, 252#u8, 177#u8, 255#u8, 59#u8, 215#u8, 14#u8, 138#u8, 15#u8, 252#u8, 42#u8, 224#u8, 251#u8, 124#u8, 63#u8, 231#u8, 83#u8, 226#u8, 150#u8, 188#u8, 103#u8, 242#u8, 205#u8, 48#u8, 27#u8, 224#u8, 209#u8]
theorem epoch_id_eq : constants.epoch_program_id = ok EPOCH_ID := by with_unfolding_all rfl

/-- `constants::crime_mint()` = `cRiMEhAxoDhcEuh3Yf7Z2QkXUXUMKbakhcVqmDsqPXc`. -/
def CRIME : anchor_lang.Pubkey := Array.make 32#usize [9#u8, 19#u8, 69#u8, 115#u8, 173#u8, 101#u8, 170#u8, 214#u8, 136#u8, 227#u8, 165#u8, 157#u8, 186#u8, 193#u8, 2#u8, 46#u8, 169#u8, 21#u8, 47#u8, 62#u8, 100#u8, 230#u8, 117#u8, 60#u8, 108#u8, 139#u8, 143#u8, 76#u8, 136#u8, 216#u8, 93#u8, 39#u8]
theorem crime_mint_eq : constants.crime_mint = ok CRIME := by with_unfolding_all rfl

/-- `constants::fraud_mint()` = `FraUdp6YhtVJYPxC2w255yAbpTsPqd8Bfhy9rC56jau5`. -/
def FRAUD : anchor_lang.Pubkey := Array.make 32#usize [220#u8, 182#u8, 237#u8, 182#u8, 158#u8, 108#u8, 85#u8, 104#u8, 64#u8, 27#u8, 92#u8, 190#u8, 78#u8, 243#u8, 159#u8, 179#u8, 73#u8, 242#u8, 138#u8, 33#u8, 96#u8, 10#u8, 243#u8, 255#u8, 101#u8, 112#u8, 198#u8, 78#u8, 196#u8, 21#u8, 143#u8, 16#u8]
theorem fraud_mint_eq : constants.fraud_mint = ok FRAUD := by with_unfolding_all rfl

theorem try_from_ok (x : U128) (y : U64)
    (h : fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Ok y)) :
    y.val = x.val ∧ x.val ≤ U64.max := by
  by_cases hle : x.val ≤ U64.max
  · simp [fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      core.num.tryFromUScalar, hle] at h
    rw [← h, FffProofs.cast_U64_val_of_le x hle]; exact ⟨rfl, hle⟩
  · simp [fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
      core.num.tryFromUScalar, hle] at h

end FffProofs.Amm
