/- Targets 95, 97 and 99 for the Vote program, on the live handlers (`VoteHandlers.lean`) and the
   run model (`VoteTrace.lean`). Target 98 (the vote-side mechanism of a known issue) and the non-vacuity witnesses are in
   `VoteWitness.lean`. -/
import FffProofs.VoteTrace
open Aeneas Aeneas.Std Result fff_vote

set_option autoImplicit false

namespace FffProofs.Vote

/-! ## Target 95: the winner rule, and the caller does not matter -/

theorem policy_burn_val : state.POLICY_BURN = 0#u8 := by simp [vote_unfold]
theorem policy_lp_val : state.POLICY_LP_ADD = 1#u8 := by simp [vote_unfold]

/-- **95 (a).** Burn wins exactly when `weight_burn > weight_lp`. -/
theorem burn_iff (hp : state.HaulPolicy) (target eff : U64) (wb wl : U128) :
    (HPFinal hp target eff wb wl).policy = state.POLICY_BURN ↔ wl.val < wb.val := by
  rw [policy_burn_val]
  simp only [HPFinal, winPolicy]
  by_cases h : wl.val < wb.val
  · simp [h]
  · simp only [gt_iff_lt, h, if_false, iff_false]; decide

/-- **95 (b).** Every tie (zero turnout included) is LP-add with the default flag set. -/
theorem tie_is_lp_default (hp : state.HaulPolicy) (target eff : U64) (wb wl : U128) (h : wb = wl) :
    (HPFinal hp target eff wb wl).policy = state.POLICY_LP_ADD ∧
    (HPFinal hp target eff wb wl).default_applied = true := by
  subst h; simp [HPFinal, winPolicy, winDefault, policy_lp_val]

/-- **95 (b').** An LP-add win on votes (`weight_lp > weight_burn`) is LP-add without the flag. -/
theorem lp_win_no_default (hp : state.HaulPolicy) (target eff : U64) (wb wl : U128)
    (h : wb.val < wl.val) :
    (HPFinal hp target eff wb wl).policy = state.POLICY_LP_ADD ∧
    (HPFinal hp target eff wb wl).default_applied = false := by
  have h1 : ¬ wl.val < wb.val := by omega
  have h2 : wb ≠ wl := by intro e; subst e; omega
  simp [HPFinal, winPolicy, winDefault, policy_lp_val, h1, h2]

/-- Finalize's tally read is a function of the tally account alone. -/
theorem tallyRead_det (t : anchor_lang.AccountInfoData) (wb wl wb' wl' : U128)
    (h1 : TallyRead t wb wl) (h2 : TallyRead t wb' wl') : wb = wb' ∧ wl = wl' := by
  rcases h1 with ⟨ho, tl, s, hd, rfl, rfl⟩ | ⟨ho, rfl, rfl⟩ <;>
  rcases h2 with ⟨ho', tl', s', hd', rfl, rfl⟩ | ⟨ho', rfl, rfl⟩
  · rw [hd] at hd'; simp at hd'; obtain ⟨rfl, -⟩ := hd'; exact ⟨rfl, rfl⟩
  · exact absurd ho ho'
  · exact absurd ho' ho
  · exact ⟨rfl, rfl⟩

/-- **95 (c), the result does not depend on who calls (or when).** Two successful finalizes of
    the same week on the same HaulPolicy and the same tally account, by any two crankers at any
    two clocks, write the same HaulPolicy. -/
theorem fin_caller_independent (ctx₁ ctx₂ ctx₁' ctx₂' : FinCtx) (target : U64)
    (c₁ c₂ : anchor_lang.Clock)
    (hhp : ctx₁.accounts.haul_policy.data = ctx₂.accounts.haul_policy.data)
    (ht : ctx₁.accounts.tally = ctx₂.accounts.tally)
    (h₁ : FinEff ctx₁ ctx₁' target c₁) (h₂ : FinEff ctx₂ ctx₂' target c₂) :
    ctx₁'.accounts.haul_policy.data = ctx₂'.accounts.haul_policy.data := by
  obtain ⟨-, wb, wl, e, -, -, -, hr, he, hp, -⟩ := h₁
  obtain ⟨-, wb', wl', e', -, -, -, hr', he', hp', -⟩ := h₂
  rw [ht] at hr
  obtain ⟨rfl, rfl⟩ := tallyRead_det _ _ _ _ _ hr hr'
  have : e = e' := UScalar.eq_of_val_eq (by omega)
  rw [hp, hp', hhp, this]

/-- **95 (c), on the live handler.** -/
theorem fin_live_caller_independent (ctx₁ ctx₂ ctx₁' ctx₂' : FinCtx) (target : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (hhp : ctx₁.accounts.haul_policy.data = ctx₂.accounts.haul_policy.data)
    (ht : ctx₁.accounts.tally = ctx₂.accounts.tally)
    (h₁ : instructions.finalize_week.handler ctx₁ target = ok (.Ok (), ctx₁'))
    (h₂ : instructions.finalize_week.handler ctx₂ target = ok (.Ok (), ctx₂')) :
    ctx₁'.accounts.haul_policy.data = ctx₂'.accounts.haul_policy.data := by
  obtain ⟨c₁, -, e₁⟩ := fin_live_eff _ _ _ rc hclk h₁
  obtain ⟨c₂, -, e₂⟩ := fin_live_eff _ _ _ rc hclk h₂
  exact fin_caller_independent _ _ _ _ _ _ _ hhp ht e₁ e₂

/-- DESER links finalize's read to the stored tally (absent = zero). -/
theorem read_of_link (t : anchor_lang.AccountInfoData) (o : Option state.Tally) (wb wl : U128)
    (hl : TallyLink t o) (hr : TallyRead t wb wl) :
    wb = (o.getD zeroTally).weight_burn ∧ wl = (o.getD zeroTally).weight_lp := by
  cases o with
  | none =>
    rcases hr with ⟨ho, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd ho hl
    · exact ⟨rfl, rfl⟩
  | some tl =>
    obtain ⟨ho, s, hd⟩ := hl
    rcases hr with ⟨-, tl', s', hd', rfl, rfl⟩ | ⟨ho', -⟩
    · rw [hd] at hd'; simp at hd'; obtain ⟨rfl, -⟩ := hd'; exact ⟨rfl, rfl⟩
    · exact absurd ho ho'

/-- **95, end to end.** In any reachable state, finalising week W sets Burn exactly when the
    burn receipts of week W outweigh its LP receipts; equal sums (zero turnout included) give
    LP-add with the default flag. -/
theorem finalize_policy_from_receipts (w : World) (hw : Reachable w) (ctx ctx' : FinCtx)
    (target : U64) (c : anchor_lang.Clock)
    (hlink : TallyLink ctx.accounts.tally (w.tally target)) (he : FinEff ctx ctx' target c) :
    (ctx'.accounts.haul_policy.data.policy = state.POLICY_BURN ↔
      sumW w.receipts target 1#u8 < sumW w.receipts target 0#u8) ∧
    (sumW w.receipts target 0#u8 = sumW w.receipts target 1#u8 →
      ctx'.accounts.haul_policy.data.policy = state.POLICY_LP_ADD ∧
      ctx'.accounts.haul_policy.data.default_applied = true) := by
  obtain ⟨-, wb, wl, eff, -, -, -, hr, -, hp, -⟩ := he
  obtain ⟨rfl, rfl⟩ := read_of_link _ _ _ _ hlink hr
  obtain ⟨hb, hl⟩ := tally_eq_sum_receipts w hw target
  simp only [World.tallyOf] at hb hl
  rw [hp, burn_iff, hb, hl]
  refine ⟨Iff.rfl, fun h => tie_is_lp_default _ _ _ _ _ (UScalar.eq_of_val_eq (by omega))⟩

/-! ## Target 97: week arithmetic -/

/-- Days since 1970-01-01 of the proleptic Gregorian date y-m-d (H. Hinnant's
    `days_from_civil`, the algorithm used by C++20 `<chrono>`). -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := (if 0 ≤ y then y else y - 399) / 400
  let yoe := y - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Day of week of a day count since 1970-01-01, 0 = Sunday … 6 = Saturday (1970-01-01 was a
    Thursday). -/
def weekday (z : Int) : Int := (z + 4) % 7

/-- Sanity checks of the calendar function against known dates. -/
theorem calendar_checks :
    daysFromCivil 1970 1 1 = 0 ∧ weekday 0 = 4 ∧
    daysFromCivil 2000 3 1 = 11017 ∧ daysFromCivil 2024 12 25 = 20082 ∧
    weekday (daysFromCivil 2024 12 25) = 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem genesis_live : constants.GENESIS_MONDAY_00_UTC.val = Genesis := by
  simp [constants.GENESIS_MONDAY_00_UTC, Genesis]

theorem week_live : constants.WEEK_SECONDS.val = Week := by
  simp only [constants.WEEK_SECONDS, Week]; rfl

/-- **97 (a).** The live genesis constant is 2024-01-01 00:00:00 UTC, a Monday, and the live
    week is exactly 7 days (mainnet build; the `devnet` feature uses 3 600 s instead). -/
theorem genesis_is_monday_midnight :
    constants.GENESIS_MONDAY_00_UTC.val % 86400 = 0 ∧
    constants.GENESIS_MONDAY_00_UTC.val / 86400 = daysFromCivil 2024 1 1 ∧
    weekday (constants.GENESIS_MONDAY_00_UTC.val / 86400) = 1 ∧
    constants.WEEK_SECONDS.val = 7 * 86400 := by
  rw [genesis_live, week_live]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Every week start `genesis + w·week` is a Monday 00:00 UTC. -/
theorem every_week_starts_monday (w : Int) :
    (Genesis + w * Week) % 86400 = 0 ∧ weekday ((Genesis + w * Week) / 86400) = 1 := by
  simp only [Genesis, Week, weekday]; omega

/-- **97 (b).** Every timestamp at or after genesis lies in exactly one week, and the live
    `current_week` returns that week; before genesis it returns an error. -/
theorem exactly_one_week (ts : I64) (h : Genesis ≤ ts.val) :
    ∃ w : U64, constants.current_week ts = ok (.Ok w) ∧
      Genesis + w.val * Week ≤ ts.val ∧ ts.val < Genesis + (w.val + 1) * Week ∧
      ∀ w' : Int, Genesis + w' * Week ≤ ts.val → ts.val < Genesis + (w' + 1) * Week →
        w' = w.val := by
  obtain ⟨w, hw, hv⟩ := current_week_ok ts h
  refine ⟨w, hw, ?_, ?_, fun w' h1 h2 => ?_⟩ <;> simp only [Genesis, Week] at * <;> omega

theorem before_genesis_err (ts : I64) (h : ts.val < Genesis) :
    ∃ e, constants.current_week ts = ok (.Err e) := current_week_err ts h

theorem current_week_bracket (ts : I64) (w : U64) (hw : constants.current_week ts = ok (.Ok w)) :
    Genesis + w.val * Week ≤ ts.val ∧ ts.val < Genesis + (w.val + 1) * Week := by
  rcases current_week_inv ts _ hw with ⟨w', hw', hge, hv⟩ | ⟨e, he, -⟩
  · simp at hw'; subst hw'; simp only [Genesis, Week] at *; omega
  · simp at he

/-- **97 (c).** A vote counts only in the week that is current when it is cast: the receipt and
    the tally it updates are for the week containing the cast's clock. -/
theorem vote_in_current_week (ctx ctx' : CastCtx) (week : U64) (choice : U8)
    (c : anchor_lang.Clock) (he : CastEff ctx ctx' week choice c) :
    Genesis + week.val * Week ≤ c.unix_timestamp.val ∧
    c.unix_timestamp.val < Genesis + (week.val + 1) * Week ∧
    ctx'.accounts.receipt.data.week_index = week ∧ ctx'.accounts.tally.data.week_index = week := by
  obtain ⟨_weight, _wb, _wl, hw, -, -, -, ht, hr, -⟩ := he
  obtain ⟨h1, h2⟩ := current_week_bracket _ _ hw
  exact ⟨h1, h2, by rw [hr], by rw [ht]⟩

/-- **97 (c), finalize side.** A week can be finalised only after it has fully ended. -/
theorem finalize_after_week_end (ctx ctx' : FinCtx) (target : U64) (c : anchor_lang.Clock)
    (he : FinEff ctx ctx' target c) :
    Genesis + (target.val + 1) * Week ≤ c.unix_timestamp.val := by
  obtain ⟨w, -, -, -, hw, ht, -⟩ := he
  have := (current_week_bracket _ _ hw).1
  have := Int.mul_le_mul_of_nonneg_right (show (target.val + 1 : Int) ≤ w.val by omega)
    (show (0 : Int) ≤ Week by decide)
  omega

/-! ## Target 99: the handlers move no lamports and no tokens -/

/-- **99, initialize.** Only the HaulPolicy record's data changes: the payer, the HaulPolicy's
    account info (lamports included) and everything else are untouched. -/
theorem init_moves_nothing (ctx ctx' : InitCtx)
    (h : instructions.initialize.handler ctx = ok (.Ok (), ctx')) :
    ctx'.accounts.payer = ctx.accounts.payer ∧
    ctx'.accounts.haul_policy.info = ctx.accounts.haul_policy.info ∧
    ctx'.remaining_accounts = ctx.remaining_accounts := by
  rw [init_spec] at h; simp at h; subst h; exact ⟨rfl, rfl, rfl⟩

/-- **99, cast_vote.** The voter, the stake account, and the tally and receipt account infos
    (lamports included) are unchanged; only the two records' data is written. -/
theorem cast_moves_nothing (ctx ctx' : CastCtx) (week : U64) (choice : U8)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.cast_vote.handler ctx week choice = ok (.Ok (), ctx')) :
    ctx'.accounts.voter = ctx.accounts.voter ∧ ctx'.accounts.user_stake = ctx.accounts.user_stake ∧
    ctx'.accounts.tally.info = ctx.accounts.tally.info ∧
    ctx'.accounts.receipt.info = ctx.accounts.receipt.info ∧
    ctx'.remaining_accounts = ctx.remaining_accounts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hti, hri, hv, hu, -, -, hra⟩ :=
    cast_ok_inv ctx ctx' week choice rc hclk h
  exact ⟨hv, hu, hti, hri, hra⟩

/-- **99, finalize_week.** The cranker, the tally account and the HaulPolicy account info
    (lamports included) are unchanged; only the HaulPolicy record's data is written. -/
theorem fin_moves_nothing (ctx ctx' : FinCtx) (target : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.finalize_week.handler ctx target = ok (.Ok (), ctx')) :
    ctx'.accounts.cranker = ctx.accounts.cranker ∧ ctx'.accounts.tally = ctx.accounts.tally ∧
    ctx'.accounts.haul_policy.info = ctx.accounts.haul_policy.info ∧
    ctx'.remaining_accounts = ctx.remaining_accounts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hi, ht, hc, hra⟩ :=
    finalize_ok_inv ctx ctx' target rc hclk h
  exact ⟨hc, ht, hi, hra⟩

end FffProofs.Vote
