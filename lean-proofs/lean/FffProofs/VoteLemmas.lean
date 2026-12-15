/- Shared lemmas and the simp set for the Vote handler proofs (`FffVote`, the live
   `programs/vote-program` at commit 09fa2c6fc, byte-identical copies in `rust/fff_vote/src`). -/
import FffVote.Funs
import FffProofs.VoteSimpAttr
open Aeneas Aeneas.Std Result fff_vote
set_option autoImplicit false

namespace FffProofs.Vote

theorem bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    (x >>= f) = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

theorem spec_exists {α} (m : Result α) (p : α → Prop) (h : m ⦃ x => p x ⦄) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- `GENESIS_MONDAY_00_UTC` (constants.rs). -/
abbrev Genesis : Int := 1704067200
/-- `WEEK_SECONDS`, mainnet arm (constants.rs; the devnet arm is 3600 and is not the live build). -/
abbrev Week : Int := 604800

theorem current_week_spec (ts : I64) (h : Genesis ≤ ts.val) :
    constants.current_week ts ⦃ r => ∃ w : U64, r = .Ok w ∧ (w.val : Int) = (ts.val - Genesis) / Week ⦄ := by
  simp only [Genesis, Week] at h ⊢
  unfold constants.current_week
  simp only [constants.GENESIS_MONDAY_00_UTC, constants.WEEK_SECONDS]
  rw [if_pos (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine ⟨i2, rfl, ?_⟩
  have hi0 : 0 ≤ i.val := by rw [hi]; omega
  have hq : i1.val = i.val / 604800 := by rw [hi1, Int.tdiv_eq_ediv_of_nonneg hi0]
  have hq0 : 0 ≤ i1.val := by rw [hq]; omega
  have hb : i1.val < 2 ^ 64 := by have := i1.hBounds; scalar_tac
  rw [hi2, IScalar.hcast_val_eq]
  simp only [UScalarTy.numBits]
  rw [Int.emod_eq_of_lt hq0 (by omega), Int.toNat_of_nonneg hq0, hq, hi]

/-- `current_week` on a timestamp at or after genesis: `Ok (floor((ts − genesis) / week))`. -/
theorem current_week_ok (ts : I64) (h : Genesis ≤ ts.val) :
    ∃ w : U64, constants.current_week ts = ok (.Ok w) ∧ (w.val : Int) = (ts.val - Genesis) / Week := by
  obtain ⟨r, hr, w, rfl, hw⟩ := spec_exists _ _ (current_week_spec ts h)
  exact ⟨w, hr, hw⟩

/-- `current_week` before genesis: `Err(BeforeGenesis)`. -/
theorem current_week_err (ts : I64) (h : ts.val < Genesis) :
    ∃ e, constants.current_week ts = ok (.Err e) := by
  unfold constants.current_week
  simp only [constants.GENESIS_MONDAY_00_UTC]
  rw [if_neg (by simp only [Genesis] at h; scalar_tac)]
  exact ⟨(), by simp [anchor_lang.error.Error.Insts.CoreConvertFromVoteError.from]⟩

/-- Everything `current_week` can return, as one statement. -/
theorem current_week_inv (ts : I64) (r) (h : constants.current_week ts = ok r) :
    (∃ w : U64, r = .Ok w ∧ Genesis ≤ ts.val ∧ (w.val : Int) = (ts.val - Genesis) / Week) ∨
    (∃ e, r = .Err e ∧ ts.val < Genesis) := by
  by_cases hg : Genesis ≤ ts.val
  · obtain ⟨w, hw, hv⟩ := current_week_ok ts hg
    rw [hw] at h; simp at h; subst h; exact Or.inl ⟨w, rfl, hg, hv⟩
  · obtain ⟨e, he⟩ := current_week_err ts (by omega)
    rw [he] at h; simp at h; subst h; exact Or.inr ⟨e, rfl, by omega⟩

/-- Rust `[u8] == [u8; N]` on byte lists (fill V1 with the `u8` instance) is list equality. -/
theorem listEqM_u8 (xs ys : List U8) :
    listEqM core.cmp.PartialEqU8 xs ys = ok (decide (xs = ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listEqM]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listEqM]
    | cons y ys =>
      simp only [listEqM, core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.eq]
      by_cases hxy : x = y
      · simp [hxy, ih]
      · simp [hxy]

theorem slice_eq_array_u8 {N : Usize} (s : Slice U8) (a : Std.Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a = ok (decide (s.val = a.val)) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.eq
  by_cases hl : s.length = N.val
  · rw [if_pos hl, listEqM_u8]
  · rw [if_neg hl]
    have : s.val ≠ a.val := by
      intro he; apply hl; have := a.property; simp [Slice.length, he, this]
    simp [this]

/-- The vote program's id `8xeFnfKe6CrzS2MZoP9qVhRCAR1KX8isDpLNuurP9Lsd`, decoded (bytes computed by
    a separate base58 decoder; the equation below checks them against fill V4). -/
def VOTE_ID : anchor_lang.Pubkey := Std.Array.make 32#usize [118#u8, 66#u8, 224#u8, 150#u8, 67#u8, 160#u8,
  185#u8, 91#u8, 10#u8, 160#u8, 87#u8, 239#u8, 11#u8, 159#u8, 165#u8, 216#u8, 166#u8, 55#u8, 27#u8,
  154#u8, 18#u8, 28#u8, 242#u8, 120#u8, 197#u8, 105#u8, 69#u8, 192#u8, 98#u8, 69#u8, 31#u8, 100#u8]
theorem vote_id_eq : ID = ok VOTE_ID := by with_unfolding_all rfl

/-- Rust `v[a..b]` on a `Vec<u8>` within bounds: the bytes from a to b. -/
@[simp, vote_unfold] theorem vec_val_len {α : Type} (v : alloc.vec.Vec α) :
    v.val.length = v.slice.val.length := rfl

theorem u128_add_cast_some (x : U128) (y : U64) (z : U128)
    (h : U128.checked_add x (UScalar.cast .U128 y) = some z) : z.val = x.val + y.val := by
  have := U128.checked_add_bv_spec x (UScalar.cast .U128 y)
  rw [h] at this
  rw [this.2.1, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := y.hBounds; simp [UScalarTy.numBits] at this ⊢; omega

theorem vec_index_range (v : alloc.vec.Vec U8) (a b : Usize) (hab : a.val ≤ b.val)
    (hb : b.val ≤ v.slice.val.length) :
    ∃ s : Slice U8, alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v
      { start := a, «end» := b } = ok s ∧ s.val = (v.slice.val.drop a.val).take (b.val - a.val) := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [if_pos ⟨hab, by simpa [Slice.length] using hb⟩]
  exact ⟨_, rfl, by rw [Slice.from_val]; rfl⟩

attribute [vote_unfold] lift
attribute [vote_unfold] state.POLICY_BURN state.POLICY_LP_ADD constants.USER_STAKE_STAKED_BALANCE_OFFSET
attribute [vote_unfold] anchor_lang.SignerData.key
attribute [vote_unfold] anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDerefMut.deref_mut
attribute [vote_unfold] anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref
attribute [vote_unfold] anchor_lang.Pubkey.to_bytes
attribute [vote_unfold] anchor_lang.OwnerRef.Insts.CoreCmpPartialEqSharedAPubkey.eq
attribute [vote_unfold] anchor_lang.DataBorrow.Insts.CoreOpsTry_traitTry.branch
attribute [vote_unfold] anchor_lang.AccountInfoData.try_borrow_data
attribute [vote_unfold] core.result.Result.map_err
attribute [vote_unfold] core.option.Option.ok_or
attribute [vote_unfold] core.result.Result.Insts.CoreOpsTry.branch
attribute [vote_unfold] core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
attribute [vote_unfold] anchor_lang.error.Error.Insts.CoreConvertFromVoteError.from
attribute [vote_unfold] instructions.cast_vote.handler.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorVoteError.call_once
attribute [vote_unfold] slice_eq_array_u8 vote_id_eq

set_option hygiene false in
/- Unfolds the `vote_unfold` set in `h`, rewriting with every hypothesis in context. -/
macro "vote_simp" : tactic => `(tactic| simp [*, vote_unfold] at h)
/- The same, on the goal (non-vacuity witnesses). -/
macro "vote_eval" : tactic => `(tactic| simp [*, vote_unfold])

end FffProofs.Vote
