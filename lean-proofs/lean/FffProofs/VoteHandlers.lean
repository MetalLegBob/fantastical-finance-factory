/- Handler-level inversions for the three live Vote instructions (`initialize`, `cast_vote`,
   `finalize_week`; `programs/vote-program/src/instructions/*.rs` at 09fa2c6fc, byte-identical
   copies in `rust/fff_vote/src/instructions/`, pinned in `pins.toml`).

   Each theorem starts from "the handler returned Ok" and recovers every check that passed and the
   exact account data written. Opaque here: `Clock::get` (V5; case-split, so every theorem holds for
   any clock) and `Tally::try_deserialize` (V9, finalize's read of the tally account). Anchor's
   account constraints (PDA seeds, `init`, `init_if_needed`, the staking-program owner check on
   `user_stake`) run before the handler and are not modelled. -/
import FffProofs.VoteLemmas
open Aeneas Aeneas.Std Result fff_vote

set_option autoImplicit false

namespace FffProofs.Vote

abbrev InitCtx := anchor_lang.Context instructions.initialize.Initialize
  instructions.initialize.InitializeBumps
abbrev CastCtx := anchor_lang.Context instructions.cast_vote.CastVote
  instructions.cast_vote.CastVoteBumps
abbrev FinCtx := anchor_lang.Context instructions.finalize_week.FinalizeWeek
  instructions.finalize_week.FinalizeWeekBumps

/-- The fresh HaulPolicy `initialize` writes: LP-add, effective week 0, nothing finalised, zero
    weights, the default flag set, zeroed reserved bytes. -/
def HP0 (bump : U8) : state.HaulPolicy :=
  { policy := 1#u8, effective_week := 0#u64, last_finalized_week := 0#u64, weight_burn := 0#u128,
    weight_lp := 0#u128, default_applied := true, bump := bump,
    reserved := Std.Array.repeat 64#usize 0#u8 }

/-! ## `initialize` -/

/-- `initialize` always succeeds and writes exactly `HP0`; every other account is unchanged. -/
theorem init_spec (ctx : InitCtx) :
    instructions.initialize.handler ctx = ok (.Ok (),
      { ctx with accounts := { ctx.accounts with
          haul_policy := { ctx.accounts.haul_policy with data := HP0 ctx.bumps.haul_policy } } }) := by
  unfold instructions.initialize.handler
  simp [vote_unfold, HP0, state.POLICY_LP_ADD]

/-! ## `finalize_week` -/

/-- How finalize reads the target week's tally: if the account is owned by the vote program, the
    weights deserialised from its data (V9); otherwise (no vote was ever cast, so the PDA was never
    created) zero and zero. -/
def TallyRead (t : anchor_lang.AccountInfoData) (wb wl : U128) : Prop :=
  (t.owner = VOTE_ID ∧ ∃ tl s, anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
      state.Tally (alloc.vec.Vec.deref t.data) = ok (.Ok tl, s) ∧ wb = tl.weight_burn ∧ wl = tl.weight_lp) ∨
  (t.owner ≠ VOTE_ID ∧ wb = 0#u128 ∧ wl = 0#u128)

/-- The HaulPolicy finalize writes for `target` with tally weights `wb`, `wl`. -/
def winPolicy (wb wl : U128) : U8 := if wb.val > wl.val then 0#u8 else 1#u8
def winDefault (wb wl : U128) : Bool := if wb.val > wl.val then false else decide (wb = wl)

def HPFinal (hp : state.HaulPolicy) (target eff : U64) (wb wl : U128) : state.HaulPolicy :=
  { hp with
    policy := winPolicy wb wl
    effective_week := eff
    last_finalized_week := target
    weight_burn := wb
    weight_lp := wl
    default_applied := winDefault wb wl }

set_option hygiene false in
/- The tail of `finalize_week` once the week and already-finalised checks have passed: the
   tally read (owner check, then deserialise) and the write, in each of its branches. -/
macro "fin_tail" hc:term : tactic => `(tactic| (
  by_cases ho : ctx.accounts.tally.owner = VOTE_ID
  · cases hd : anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize state.Tally
        (alloc.vec.Vec.deref ctx.accounts.tally.data) with
    | vis i k => vote_simp
    | div => vote_simp
    | ret p =>
    obtain ⟨r2, sl⟩ := p
    cases r2 with
    | Err e => vote_simp
    | Ok tl =>
    by_cases hwl : tl.weight_lp.val < tl.weight_burn.val
    · vote_simp; subst h
      exact ⟨c, w, tl.weight_burn, tl.weight_lp, i, rfl, hw, ht, $hc,
        Or.inl ⟨ho, tl, sl, hd, rfl, rfl⟩, hiv, by simp [HPFinal, winPolicy, winDefault, hwl,
          state.POLICY_BURN], rfl, rfl, rfl, rfl⟩
    · vote_simp; subst h
      exact ⟨c, w, tl.weight_burn, tl.weight_lp, i, rfl, hw, ht, $hc,
        Or.inl ⟨ho, tl, sl, hd, rfl, rfl⟩, hiv, by simp [HPFinal, winPolicy, winDefault, hwl,
          state.POLICY_LP_ADD], rfl, rfl, rfl, rfl⟩
  · vote_simp; subst h
    exact ⟨c, w, 0#u128, 0#u128, i, rfl, hw, ht, $hc, Or.inr ⟨ho, rfl, rfl⟩, hiv,
      by simp [HPFinal, winPolicy, winDefault, state.POLICY_LP_ADD], rfl, rfl, rfl, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- Inversion: every way the live `finalize_week` can return Ok. -/
theorem finalize_ok_inv (ctx ctx' : FinCtx) (target : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.finalize_week.handler ctx target = ok (.Ok (), ctx')) :
    ∃ c w wb wl eff,
      rc = .Ok c ∧ constants.current_week c.unix_timestamp = ok (.Ok w) ∧
      target.val < w.val ∧
      (ctx.accounts.haul_policy.data.effective_week.val = 0 ∨
        ctx.accounts.haul_policy.data.last_finalized_week.val < target.val) ∧
      TallyRead ctx.accounts.tally wb wl ∧
      eff.val = target.val + 1 ∧
      ctx'.accounts.haul_policy.data = HPFinal ctx.accounts.haul_policy.data target eff wb wl ∧
      ctx'.accounts.haul_policy.info = ctx.accounts.haul_policy.info ∧
      ctx'.accounts.tally = ctx.accounts.tally ∧ ctx'.accounts.cranker = ctx.accounts.cranker ∧
      ctx'.remaining_accounts = ctx.remaining_accounts := by
  unfold instructions.finalize_week.handler at h
  rw [hclk] at h
  cases rc with
  | Err e => vote_simp
  | Ok c =>
  cases hw : constants.current_week c.unix_timestamp with
  | vis i k => vote_simp
  | div => vote_simp
  | ret r =>
  cases r with
  | Err e => vote_simp
  | Ok w =>
  by_cases ht : target.val < w.val
  swap; · vote_simp
  have hwb : w.val < U64.max := by
    rcases current_week_inv _ _ hw with ⟨w', hw', -, hv⟩ | ⟨e, he, -⟩
    · simp at hw'; subst hw'
      have := c.unix_timestamp.hBounds
      simp only [Genesis, Week] at hv
      have h2 : (c.unix_timestamp.val - 1704067200) / 604800 < 2 ^ 63 := by
        have : c.unix_timestamp.val < 2 ^ 63 := by scalar_tac
        omega
      rw [U64.max_eq]; omega
    · simp at he
  obtain ⟨i, hi, hiv⟩ := spec_exists _ _ (U64.add_spec (x := target) (y := 1#u64) (by scalar_tac))
  by_cases he : ctx.accounts.haul_policy.data.effective_week = 0#u64
  · fin_tail (Or.inl (by rw [he]; rfl))
  · by_cases hl : ctx.accounts.haul_policy.data.last_finalized_week.val < target.val
    · fin_tail (Or.inr hl)
    · vote_simp

/-! ## `cast_vote` -/

/-- What `cast_vote` reads out of the `user_stake` account bytes: at least 48 bytes,
the staking program's `UserStake` discriminator at 0..8, the voter's key at 8..40,
and the weight as the little-endian u64 at 40..48 (`staked_balance`). -/
def StakeRead (data : alloc.vec.Vec U8) (key : anchor_lang.Pubkey) (weight : U64) : Prop :=
  48 ≤ data.slice.val.length ∧
  data.slice.val.take 8 = constants.USER_STAKE_DISCRIMINATOR.val ∧
  (data.slice.val.drop 8).take 32 = key.val ∧
  ∃ a : Array U8 8#usize, weight = core.num.U64.from_le_bytes a ∧
    a.val = (data.slice.val.drop 40).take 8

/-- The tally update: the weight goes on the chosen side only, exactly once. -/
def CastAdd (choice : U8) (t : state.Tally) (weight : U64) (wb wl : U128) : Prop :=
  (choice = 0#u8 ∧ wb.val = t.weight_burn.val + weight.val ∧ wl = t.weight_lp) ∨
  (choice = 1#u8 ∧ wl.val = t.weight_lp.val + weight.val ∧ wb = t.weight_burn)

set_option hygiene false in
macro "cast_tail" hc:term : tactic => `(tactic| (
  simp [*, vote_unfold, core.array.TryFromArrayCopySlice.try_from] at h
  split_ifs at h with hd hk
  all_goals (try simp at h)
  split_ifs at h with hp
  all_goals (try simp at h)
  split at h
  all_goals (try simp at h)
  rename_i v4 hca
  obtain ⟨-, rfl⟩ := h
  refine ⟨c, _, _, _, rfl, hw, ⟨hlen, hd, hk, _, rfl, Array.from_val _ _⟩, hp, $hc, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))

set_option maxHeartbeats 4000000 in
/-- **cast_vote inversion.** A successful `cast_vote(week, choice)` means: the clock read
succeeded, `week` is the current week, the user-stake bytes are a well-formed `UserStake`
for the signing voter with positive weight, and the handler wrote exactly
(a) the tally for `week` with the weight added to the chosen side only, and
(b) a receipt `{voter, week, choice, weight, bump}`. Nothing else changes. -/
theorem cast_ok_inv (ctx ctx' : CastCtx) (week : U64) (choice : U8)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.cast_vote.handler ctx week choice = ok (.Ok (), ctx')) :
    ∃ c weight wb wl, rc = .Ok c ∧ constants.current_week c.unix_timestamp = ok (.Ok week) ∧
      StakeRead ctx.accounts.user_stake.data ctx.accounts.voter.info.key weight ∧
      0 < weight.val ∧ CastAdd choice ctx.accounts.tally.data weight wb wl ∧
      ctx'.accounts.tally.data =
        state.Tally.mk week wb wl ctx.bumps.tally ctx.accounts.tally.data.reserved ∧
      ctx'.accounts.receipt.data =
        state.Receipt.mk ctx.accounts.voter.info.key week choice weight ctx.bumps.receipt ∧
      ctx'.accounts.tally.info = ctx.accounts.tally.info ∧
      ctx'.accounts.receipt.info = ctx.accounts.receipt.info ∧
      ctx'.accounts.voter = ctx.accounts.voter ∧
      ctx'.accounts.user_stake = ctx.accounts.user_stake ∧
      ctx'.bumps = ctx.bumps ∧ ctx'.program_id = ctx.program_id ∧
      ctx'.remaining_accounts = ctx.remaining_accounts := by
  unfold instructions.cast_vote.handler at h
  rw [hclk] at h
  cases rc with
  | Err e => by_cases h0 : choice = 0#u8 <;> by_cases h1 : choice = 1#u8 <;> vote_simp
  | Ok c =>
  cases hw : constants.current_week c.unix_timestamp with
  | vis i k => by_cases h0 : choice = 0#u8 <;> by_cases h1 : choice = 1#u8 <;> vote_simp
  | div => by_cases h0 : choice = 0#u8 <;> by_cases h1 : choice = 1#u8 <;> vote_simp
  | ret r =>
  cases r with
  | Err e => by_cases h0 : choice = 0#u8 <;> by_cases h1 : choice = 1#u8 <;> vote_simp
  | Ok w =>
  by_cases hwk : week = w
  swap; · by_cases h0 : choice = 0#u8 <;> by_cases h1 : choice = 1#u8 <;> vote_simp
  subst hwk
  obtain ⟨i1, hi1, hiv1⟩ := spec_exists _ _ (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
  have hi1v : i1.val = 48 := by simp at hiv1; omega
  by_cases hlen : 48 ≤ ctx.accounts.user_stake.data.slice.val.length
  swap; · by_cases h0 : choice = 0#u8 <;> by_cases h1 : choice = 1#u8 <;> vote_simp
  obtain ⟨s0, hs0, hv0⟩ := vec_index_range ctx.accounts.user_stake.data 0#usize 8#usize (by decide) (by simp; omega)
  obtain ⟨s1, hs1, hv1⟩ := vec_index_range ctx.accounts.user_stake.data 8#usize 40#usize (by decide) (by simp; omega)
  obtain ⟨s2, hs2, hv2⟩ := vec_index_range ctx.accounts.user_stake.data 40#usize i1 (by simp [hi1v]) (by simp [hi1v]; omega)
  have hs2len : s2.length = (8#usize).val := by
    simp only [Slice.length, hv2, hi1v, List.length_take, List.length_drop]; simp; omega
  by_cases h0 : choice = 0#u8
  · subst h0
    cast_tail (Or.inl ⟨rfl, u128_add_cast_some _ _ _ hca, rfl⟩)
  by_cases h1 : choice = 1#u8
  · subst h1
    cast_tail (Or.inr ⟨rfl, u128_add_cast_some _ _ _ hca, rfl⟩)
  vote_simp

end FffProofs.Vote
