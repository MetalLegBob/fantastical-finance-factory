/- Non-vacuity witnesses for the Vote theorems, and target 98 (the vote-side mechanism of a known issue).

   Convention as for the staking and AMM witnesses: the opaque calls are hypotheses
   (`Clock::get` returns a given clock; for a finalize that reads an existing tally, the opaque
   deserialise returns it). Each such hypothesis is about an unconstrained opaque constant, so it
   is satisfiable. -/
import FffProofs.VoteTargets
open Aeneas Aeneas.Std Result fff_vote

set_option autoImplicit false

namespace FffProofs.Vote.Witness
open FffProofs.Vote

def KA : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 1#u8)
def KX : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 9#u8)
def DISC_L : List U8 := [102#u8, 53#u8, 163#u8, 107#u8, 9#u8, 138#u8, 87#u8, 153#u8]
def S_L : List U8 := [0#u8, 202#u8, 154#u8, 59#u8, 0#u8, 0#u8, 0#u8, 0#u8]
def S_A : Array U8 8#usize := Array.make 8#usize [0#u8, 202#u8, 154#u8, 59#u8, 0#u8, 0#u8, 0#u8, 0#u8]
def vecOf (l : List U8) (h : l.length ≤ 48) : alloc.vec.Vec U8 := ⟨Slice.from l (by scalar_tac)⟩
def stakeVec (k : anchor_lang.Pubkey) : alloc.vec.Vec U8 :=
  vecOf (DISC_L ++ k.val ++ S_L) (by simp [DISC_L, S_L])
def emptyVec : alloc.vec.Vec U8 := vecOf [] (by simp)
def ai (k : anchor_lang.Pubkey) : anchor_lang.AccountInfoData := ⟨k, 0#u64, true, true, k, emptyVec⟩
def r0 : state.Receipt := ⟨KX, 0#u64, 0#u8, 0#u64, 0#u8⟩

def castCtx (k : anchor_lang.Pubkey) (t : state.Tally) : CastCtx :=
  { program_id := KX,
    accounts := {
      voter := ⟨ai k⟩
      user_stake := { ai KX with data := stakeVec k }
      tally := ⟨t, ai KX, ()⟩
      receipt := ⟨r0, ai KX, ()⟩
      system_program := ⟨()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

set_option maxHeartbeats 4000000 in
/-- Forward direction for `cast_vote` (choice 0): if the clock is in week W, the stake bytes are a
    well-formed UserStake for the voter with positive weight and the burn counter has room, the
    live handler returns Ok. -/
theorem cast_ok_of (ctx : CastCtx) (W : U64) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hw : constants.current_week c.unix_timestamp = ok (.Ok W))
    (a : Array U8 8#usize)
    (hlen : 48 ≤ ctx.accounts.user_stake.data.slice.val.length)
    (hd : ctx.accounts.user_stake.data.slice.val.take 8 = constants.USER_STAKE_DISCRIMINATOR.val)
    (hk : (ctx.accounts.user_stake.data.slice.val.drop 8).take 32 = ctx.accounts.voter.info.key.val)
    (ha : a.val = (ctx.accounts.user_stake.data.slice.val.drop 40).take 8)
    (hpos : 0 < (core.num.U64.from_le_bytes a).val) (z : U128)
    (hz : U128.checked_add ctx.accounts.tally.data.weight_burn
      (UScalar.cast .U128 (core.num.U64.from_le_bytes a)) = some z) :
    ∃ ctx', instructions.cast_vote.handler ctx W 0#u8 = ok (.Ok (), ctx') := by
  unfold instructions.cast_vote.handler
  obtain ⟨i1, hi1, hiv1⟩ := spec_exists _ _ (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
  have hi1v : i1.val = 48 := by simp at hiv1; omega
  obtain ⟨s0, hs0, hv0⟩ := vec_index_range ctx.accounts.user_stake.data 0#usize 8#usize (by decide) (by simp; omega)
  obtain ⟨s1, hs1, hv1⟩ := vec_index_range ctx.accounts.user_stake.data 8#usize 40#usize (by decide) (by simp; omega)
  obtain ⟨s2, hs2, hv2⟩ := vec_index_range ctx.accounts.user_stake.data 40#usize i1 (by simp [hi1v]) (by simp [hi1v]; omega)
  have hs2len : s2.length = (8#usize).val := by
    simp only [Slice.length, hv2, hi1v, List.length_take, List.length_drop]; simp; omega
  have hA : ∀ h, Array.from s2.val h = a := fun h =>
    Aeneas.Std.Array.ext _ _ (by rw [Array.from_val, ha, hv2, hi1v]; simp)
  simp [hclk, hw, vote_unfold, hi1, hs0, hs1, hs2, hv0, hv1, hd, hk, hlen, hs2len,
    core.array.TryFromArrayCopySlice.try_from, hi1v, hA, hpos, hz]

def KB : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 2#u8)

theorem stake_len (k : anchor_lang.Pubkey) : (stakeVec k).slice.val.length = 48 := by
  simp [stakeVec, vecOf, Slice.from_val, DISC_L, S_L]
theorem stake_disc (k : anchor_lang.Pubkey) :
    (stakeVec k).slice.val.take 8 = constants.USER_STAKE_DISCRIMINATOR.val := by
  simp [stakeVec, vecOf, Slice.from_val, DISC_L, constants.USER_STAKE_DISCRIMINATOR]
theorem stake_key (k : anchor_lang.Pubkey) : ((stakeVec k).slice.val.drop 8).take 32 = k.val := by
  simp [stakeVec, vecOf, Slice.from_val, DISC_L]
theorem stake_amt (k : anchor_lang.Pubkey) : S_A.val = ((stakeVec k).slice.val.drop 40).take 8 := by
  simp [stakeVec, vecOf, Slice.from_val, DISC_L, S_A, S_L]
theorem s_val : (core.num.U64.from_le_bytes S_A).val = 1000000000 := by decide

theorem u128_checked_add_ok (x y : U128) (h : x.val + y.val ≤ U128.max) :
    ∃ z, U128.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have := U128.checked_add_bv_spec x y
  split at this
  · rename_i z hz; exact ⟨z, hz, this.2.1⟩
  · omega

theorem cast_s_val : (UScalar.cast .U128 (core.num.U64.from_le_bytes S_A)).val = 1000000000 := by
  rw [UScalar.cast_val_eq, s_val]; decide

/-- **Live witness, cast_vote.** With the clock in week W, a voter whose UserStake bytes hold
    1 000 000 000 raw units casts Burn on any tally with room: the live handler returns Ok. -/
theorem cast_reachable (k : anchor_lang.Pubkey) (t : state.Tally) (c : anchor_lang.Clock) (W : U64)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hw : constants.current_week c.unix_timestamp = ok (.Ok W))
    (hroom : t.weight_burn.val + 1000000000 ≤ U128.max) :
    ∃ ctx', instructions.cast_vote.handler (castCtx k t) W 0#u8 = ok (.Ok (), ctx') := by
  obtain ⟨z, hz, -⟩ := u128_checked_add_ok t.weight_burn (UScalar.cast .U128 (core.num.U64.from_le_bytes S_A))
    (by rw [cast_s_val]; exact hroom)
  exact cast_ok_of (castCtx k t) W c hclk hw S_A (by simp [castCtx, stake_len])
    (by simpa [castCtx] using stake_disc k) (by simpa [castCtx, ai] using stake_key k)
    (by simpa [castCtx] using stake_amt k) (by rw [s_val]; decide) z (by simpa [castCtx] using hz)

theorem weight_of_stake (k key : anchor_lang.Pubkey) (weight : U64)
    (h : StakeRead (stakeVec k) key weight) : weight.val = 1000000000 := by
  obtain ⟨-, -, -, a, rfl, ha⟩ := h
  have : a = S_A := Aeneas.Std.Array.ext _ _ (by rw [ha, ← stake_amt k])
  rw [this, s_val]

theorem pk_ne (a b : List U8) (ha : a.length = 32) (hb : b.length = 32) (h : a ≠ b) :
    (Array.make 32#usize a ha : anchor_lang.Pubkey) ≠ Array.make 32#usize b hb := by
  intro e; apply h; have := congrArg (fun x : Aeneas.Std.Array U8 32#usize => x.val) e
  simpa [Array.make] using this

theorem ka_ne_kb : KA ≠ KB := pk_ne _ _ _ _ (by decide)

/-! ## Target 98 (mechanism only): the vote program compares nothing across stake accounts -/

/-- The HaulPolicy `initialize` writes with bump 0. -/
def HPX : state.HaulPolicy := HP0 0#u8

/-- The week-W tally after the two Burn votes below. -/
def TallyAfter (W : U64) : state.Tally :=
  state.Tally.mk W 2000000000#u128 0#u128 0#u8 zeroTally.reserved

/-- **98 (mechanism only).** Two wallets whose stake accounts each read S = 1 000 000 000 raw
    units vote Burn in the same week through the live handler; the run is reachable and the week's
    burn counter is 2·S. On its own this is ordinary behaviour (two stakes, two votes). It shows the
    mechanism of the known issue: the vote program compares nothing across stake accounts. That
    the same S tokens (staked by A, unstaked, moved to B and staked again) count twice needs the
    staking side as well; that joint Staking + Vote run is NOT proven here, only argued. -/
theorem two_wallets_double_weight (c : anchor_lang.Clock) (W : U64)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hw : constants.current_week c.unix_timestamp = ok (.Ok W)) :
    ∃ w, Reachable w ∧ w.receipts.length = 2 ∧
      (∀ r ∈ w.receipts, r.weight.val = 1000000000 ∧ r.week_index = W ∧ r.choice = 0#u8) ∧
      w.receipts.map (·.voter) = [KB, KA] ∧
      (w.tallyOf W).weight_burn.val = 2 * 1000000000 ∧
      w.tally W = some (TallyAfter W) ∧ w.hp = HPX ∧ w.finalized = [] := by
  -- cast 1: wallet A on a fresh tally
  let w0 := World.init 0#u8
  have h0 : w0.tallyOf W = zeroTally := rfl
  obtain ⟨ctxA', hA⟩ := cast_reachable KA (w0.tallyOf W) c W hclk hw
    (by rw [h0, U128.max_eq]; simp [zeroTally])
  obtain ⟨cA, -, eA⟩ := cast_live_eff _ _ _ _ _ hclk hA
  have s1 := Step.cast w0 (castCtx KA (w0.tallyOf W)) ctxA' W 0#u8 cA rfl
    (by simp [HasReceipt, w0, World.init]) eA
  obtain ⟨wA, wbA, wlA, -, hsA, -, haA, htA, hrA, -⟩ := eA
  have hwA := weight_of_stake KA _ _ hsA
  have hbA : wbA.val = 1000000000 := by
    rcases haA with ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [h, hwA, h0]; rfl
    · exact absurd h (by decide)
  -- cast 2: wallet B, same week, on the tally A left
  let w1 : World := { w0 with tally := upd w0.tally W ctxA'.accounts.tally.data,
                              receipts := ctxA'.accounts.receipt.data :: w0.receipts }
  have h1 : w1.tallyOf W = ctxA'.accounts.tally.data := by simp [w1, World.tallyOf, upd]
  obtain ⟨ctxB', hB⟩ := cast_reachable KB (w1.tallyOf W) c W hclk hw
    (by rw [h1, htA, U128.max_eq]; simp only [hbA]; omega)
  obtain ⟨cB, -, eB⟩ := cast_live_eff _ _ _ _ _ hclk hB
  have s2 := Step.cast w1 (castCtx KB (w1.tallyOf W)) ctxB' W 0#u8 cB rfl
    (by
      simp only [HasReceipt, w1, w0, World.init, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨r, rfl, hv, -⟩
      rw [hrA] at hv; exact ka_ne_kb (by simpa [castCtx, ai] using hv)) eB
  obtain ⟨wB, wbB, wlB, -, hsB, -, haB, htB, hrB, -⟩ := eB
  have hwB := weight_of_stake KB _ _ hsB
  refine ⟨{ w1 with tally := upd w1.tally W ctxB'.accounts.tally.data,
                    receipts := ctxB'.accounts.receipt.data :: w1.receipts },
    ⟨0#u8, Relation.ReflTransGen.single s1 |>.tail s2⟩, ?_, ?_, ?_, ?_, ?_, by rfl, by rfl⟩
  · simp [w1, w0, World.init]
  · intro r hr
    simp only [w1, w0, World.init, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hrB]; exact ⟨hwB, rfl, rfl⟩
    · rw [hrA]; exact ⟨hwA, rfl, rfl⟩
  · simp [w1, w0, World.init, hrA, hrB, castCtx, ai]
  · simp only [World.tallyOf, upd, if_true, Option.getD_some, htB]
    rcases haB with ⟨-, h, -⟩ | ⟨h, -⟩
    · rw [h, hwB, h1, htA]; show wbA.val + 1000000000 = 2 * 1000000000; omega
    · exact absurd h (by decide)
  · simp only [upd, if_true, htB, TallyAfter]
    rcases haB with ⟨-, h, hl⟩ | ⟨h, -⟩
    · have hb : wbB = 2000000000#u128 := UScalar.eq_of_val_eq (by
        rw [h, hwB, h1, htA]; show wbA.val + 1000000000 = 2000000000; omega)
      have hlA : wlA = 0#u128 := by
        rcases haA with ⟨-, -, h'⟩ | ⟨h', -⟩
        · rw [h', h0]; rfl
        · exact absurd h' (by decide)
      rw [hb, hl, h1, htA, hlA]; simp [castCtx, h1, htA, h0]
    · exact absurd h (by decide)

/-! ## finalize_week witnesses -/

def finCtx (tal : anchor_lang.AccountInfoData) (hp : state.HaulPolicy) : FinCtx :=
  { program_id := KX,
    accounts := { cranker := ⟨ai KX⟩, tally := tal, haul_policy := ⟨hp, ai KX, ()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8⟩, remaining_accounts := Slice.new _, _p := () }

set_option maxHeartbeats 4000000 in
/-- **Live witness, finalize_week, tally present.** With the clock past week `target`, a first
    finalize (or one above the last finalised week) on a vote-owned tally that deserialises to
    `tl` returns Ok. -/
theorem fin_ok_of (ctx : FinCtx) (target w : U64) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hw : constants.current_week c.unix_timestamp = ok (.Ok w)) (ht : target.val < w.val)
    (hg : ctx.accounts.haul_policy.data.effective_week = 0#u64 ∨
      ctx.accounts.haul_policy.data.last_finalized_week.val < target.val)
    (tl : state.Tally) (s : Slice U8) (ho : ctx.accounts.tally.owner = VOTE_ID)
    (hd : anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize state.Tally
        (alloc.vec.Vec.deref ctx.accounts.tally.data) = ok (.Ok tl, s)) :
    ∃ ctx', instructions.finalize_week.handler ctx target = ok (.Ok (), ctx') := by
  have hwb : w.val < U64.max := by
    rcases current_week_inv _ _ hw with ⟨w', hw', -, hv⟩ | ⟨e, he, -⟩
    · simp at hw'; subst hw'
      have : c.unix_timestamp.val < 2 ^ 63 := by scalar_tac
      simp only [Genesis, Week] at hv
      rw [U64.max_eq]; omega
    · simp at he
  obtain ⟨i, hi, -⟩ := spec_exists _ _ (U64.add_spec (x := target) (y := 1#u64) (by scalar_tac))
  unfold instructions.finalize_week.handler
  rcases hg with he | hl
  · by_cases hwl : tl.weight_lp.val < tl.weight_burn.val <;>
      simp [hclk, hw, ht, he, ho, hd, hi, hwl, vote_unfold]
  · by_cases he : ctx.accounts.haul_policy.data.effective_week = 0#u64 <;>
    by_cases hwl : tl.weight_lp.val < tl.weight_burn.val <;>
      simp [hclk, hw, ht, he, hl, ho, hd, hi, hwl, vote_unfold]

set_option maxHeartbeats 4000000 in
/-- **Live witness, finalize_week, zero turnout.** No tally was ever created (the account is not
    vote-owned): finalize still succeeds, on the zero branch. -/
theorem fin_ok_absent (ctx : FinCtx) (target w : U64) (c : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hw : constants.current_week c.unix_timestamp = ok (.Ok w)) (ht : target.val < w.val)
    (he : ctx.accounts.haul_policy.data.effective_week = 0#u64)
    (ho : ctx.accounts.tally.owner ≠ VOTE_ID) :
    ∃ ctx', instructions.finalize_week.handler ctx target = ok (.Ok (), ctx') := by
  have hwb : w.val < U64.max := by
    rcases current_week_inv _ _ hw with ⟨w', hw', -, hv⟩ | ⟨e, he, -⟩
    · simp at hw'; subst hw'
      have : c.unix_timestamp.val < 2 ^ 63 := by scalar_tac
      simp only [Genesis, Week] at hv
      rw [U64.max_eq]; omega
    · simp at he
  obtain ⟨i, hi, -⟩ := spec_exists _ _ (U64.add_spec (x := target) (y := 1#u64) (by scalar_tac))
  unfold instructions.finalize_week.handler
  simp [hclk, hw, ht, he, ho, hi, vote_unfold]

/-! ## A whole run: initialize → two votes in week W → finalize W (Burn wins) -/

/-- The clock hypotheses below are satisfiable: genesis is in week 0 and genesis + 1 week in
    week 1. -/
theorem weeks_exist :
    constants.current_week 1704067200#i64 = ok (.Ok 0#u64) ∧
    constants.current_week 1704672000#i64 = ok (.Ok 1#u64) := by
  constructor
  · obtain ⟨w, hw, hv⟩ := current_week_ok 1704067200#i64 (by simp [Genesis])
    have : w = 0#u64 := UScalar.eq_of_val_eq (by simp only [Genesis, Week] at hv; simp at hv ⊢; omega)
    rw [← this]; exact hw
  · obtain ⟨w, hw, hv⟩ := current_week_ok 1704672000#i64 (by simp [Genesis])
    have : w = 1#u64 := UScalar.eq_of_val_eq (by simp only [Genesis, Week] at hv; simp at hv ⊢; omega)
    rw [← this]; exact hw

def talAcct (D : alloc.vec.Vec U8) : anchor_lang.AccountInfoData :=
  ⟨KX, 0#u64, false, false, VOTE_ID, D⟩

/-- **Non-vacuity of the run theorems (94, 95, 96).** Under satisfiable hypotheses (the clock
    during the votes is in week W, and the opaque deserialise reads the stored tally back), there
    is a reachable state with two receipts, a further `Step` (finalize W, at any clock in a later
    week) is possible from it, and it sets Burn for week W + 1. -/
theorem vote_run_not_vacuous (c c₂ : anchor_lang.Clock) (W w₂ : U64)
    (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (hw : constants.current_week c.unix_timestamp = ok (.Ok W))
    (hw₂ : constants.current_week c₂.unix_timestamp = ok (.Ok w₂)) (hlt : W.val < w₂.val)
    (D : alloc.vec.Vec U8) (s : Slice U8)
    (hd : anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize state.Tally
        (alloc.vec.Vec.deref D) = ok (.Ok (TallyAfter W), s)) :
    ∃ w w', Reachable w ∧ Step w w' ∧ w.receipts.length = 2 ∧
      w'.hp.policy = state.POLICY_BURN ∧ w'.hp.effective_week.val = W.val + 1 ∧
      w'.finalized = [W] := by
  obtain ⟨w, hR, hlen, -, -, -, htw, hhp, hfin⟩ := two_wallets_double_weight c W hclk hw
  obtain ⟨eff, -, heff⟩ := spec_exists _ _ (U64.add_spec (x := W) (y := 1#u64)
    (by have := w₂.hBounds; scalar_tac))
  let ctx := finCtx (talAcct D) HPX
  let ctx' : FinCtx := { ctx with accounts := { ctx.accounts with haul_policy :=
    { ctx.accounts.haul_policy with data := HPFinal HPX W eff 2000000000#u128 0#u128 } } }
  have hE : FinEff ctx ctx' W c₂ :=
    ⟨w₂, 2000000000#u128, 0#u128, eff, hw₂, hlt, Or.inl (by simp [ctx, finCtx, HPX, HP0]),
      Or.inl ⟨rfl, TallyAfter W, s, hd, rfl, rfl⟩, by simpa using heff, rfl, rfl, rfl, rfl⟩
  have hS := Step.finalize w ctx ctx' W c₂ (by simp [ctx, finCtx, hhp])
    (by rw [htw]; exact ⟨rfl, s, hd⟩) hE
  refine ⟨w, _, hR, hS, hlen, ?_, ?_, by simp [hfin]⟩
  · show (HPFinal HPX W eff 2000000000#u128 0#u128).policy = state.POLICY_BURN
    rw [burn_iff]; decide
  · show eff.val = W.val + 1; simpa using heff

end FffProofs.Vote.Witness
