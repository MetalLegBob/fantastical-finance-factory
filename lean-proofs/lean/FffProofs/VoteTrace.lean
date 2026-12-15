/- Any-run invariants for the Vote program (targets 94 and 96).

   About the clock. `Clock::get()` is one opaque constant in the Lean model, so two live-handler
   hypotheses `Clock.get = ok rc₁` and `Clock.get = ok rc₂` force rc₁ = rc₂. A run that votes in
   week W and then finalises W needs two different clocks, so chaining live-handler hypotheses
   would make such runs impossible and the invariants vacuous. Instead each step below carries the
   handler's *effect* at that step's own clock `c` (`CastEff`, `FinEff`). `cast_live_eff` and
   `fin_live_eff` prove that every successful live handler run, at whatever clock, has exactly
   that effect. So every real sequence of transactions is a run of `Step`, and the invariants hold
   for it.

   Assumptions beyond the handler theorems (Anchor's account constraints, which run before the
   handler and are not in the model), each named where it is used:
   SEEDS  the tally account a cast/finalize touches is the PDA for its week argument;
   FRESH  a cast's tally account starts from Anchor's zeroed record when it does not yet exist
          (`init_if_needed`), else it is the stored tally for that week;
   ONCE   a receipt PDA (voter, week) can be created once (`init` fails if it exists);
   DESER  finalize's tally read sees the stored tally: if the week's tally exists the account is
          owned by the vote program and deserialises to it; if not, it is not vote-owned;
   SINGLE the HaulPolicy finalize reads and writes is the singleton, created once by `initialize`. -/
import FffProofs.VoteHandlers
open Aeneas Aeneas.Std Result fff_vote

set_option autoImplicit false

namespace FffProofs.Vote

/-! ## Step effects (the inversions, packaged per step clock) -/

/-- The effect of one successful `cast_vote(week, choice)` at clock `c`. -/
def CastEff (ctx ctx' : CastCtx) (week : U64) (choice : U8) (c : anchor_lang.Clock) : Prop :=
  ∃ weight wb wl, constants.current_week c.unix_timestamp = ok (.Ok week) ∧
    StakeRead ctx.accounts.user_stake.data ctx.accounts.voter.info.key weight ∧
    0 < weight.val ∧ CastAdd choice ctx.accounts.tally.data weight wb wl ∧
    ctx'.accounts.tally.data =
      state.Tally.mk week wb wl ctx.bumps.tally ctx.accounts.tally.data.reserved ∧
    ctx'.accounts.receipt.data =
      state.Receipt.mk ctx.accounts.voter.info.key week choice weight ctx.bumps.receipt ∧
    ctx'.accounts.tally.info = ctx.accounts.tally.info ∧
    ctx'.accounts.receipt.info = ctx.accounts.receipt.info ∧
    ctx'.accounts.voter = ctx.accounts.voter ∧
    ctx'.accounts.user_stake = ctx.accounts.user_stake

/-- The effect of one successful `finalize_week(target)` at clock `c`. -/
def FinEff (ctx ctx' : FinCtx) (target : U64) (c : anchor_lang.Clock) : Prop :=
  ∃ w wb wl eff, constants.current_week c.unix_timestamp = ok (.Ok w) ∧
    target.val < w.val ∧
    (ctx.accounts.haul_policy.data.effective_week.val = 0 ∨
      ctx.accounts.haul_policy.data.last_finalized_week.val < target.val) ∧
    TallyRead ctx.accounts.tally wb wl ∧
    eff.val = target.val + 1 ∧
    ctx'.accounts.haul_policy.data = HPFinal ctx.accounts.haul_policy.data target eff wb wl ∧
    ctx'.accounts.haul_policy.info = ctx.accounts.haul_policy.info ∧
    ctx'.accounts.tally = ctx.accounts.tally ∧ ctx'.accounts.cranker = ctx.accounts.cranker

/-- Every successful live `cast_vote`, at any clock, has effect `CastEff` at that clock. -/
theorem cast_live_eff (ctx ctx' : CastCtx) (week : U64) (choice : U8)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.cast_vote.handler ctx week choice = ok (.Ok (), ctx')) :
    ∃ c, rc = .Ok c ∧ CastEff ctx ctx' week choice c := by
  obtain ⟨c, weight, wb, wl, hc, hw, hs, hp, ha, ht, hr, hti, hri, hv, hu, -⟩ :=
    cast_ok_inv ctx ctx' week choice rc hclk h
  exact ⟨c, hc, weight, wb, wl, hw, hs, hp, ha, ht, hr, hti, hri, hv, hu⟩

/-- Every successful live `finalize_week`, at any clock, has effect `FinEff` at that clock. -/
theorem fin_live_eff (ctx ctx' : FinCtx) (target : U64)
    (rc : core.result.Result anchor_lang.Clock anchor_lang.error.Error)
    (hclk : anchor_lang.Clock.get = ok rc)
    (h : instructions.finalize_week.handler ctx target = ok (.Ok (), ctx')) :
    ∃ c, rc = .Ok c ∧ FinEff ctx ctx' target c := by
  obtain ⟨c, w, wb, wl, eff, hc, hw, ht, hg, hr, he, hp, hi, htl, hcr, -⟩ :=
    finalize_ok_inv ctx ctx' target rc hclk h
  exact ⟨c, hc, w, wb, wl, eff, hw, ht, hg, hr, he, hp, hi, htl, hcr⟩

/-! ## The world and its steps -/

/-- What Anchor's `init` gives a fresh Tally before the handler writes it: all zero. -/
def zeroTally : state.Tally :=
  { week_index := 0#u64, weight_burn := 0#u128, weight_lp := 0#u128, bump := 0#u8,
    reserved := Std.Array.repeat 32#usize 0#u8 }

/-- The vote program's state: the tally PDA of each week (`none` = not created), every receipt
    ever created (newest first), the HaulPolicy singleton, and (ghost) the list of weeks
    finalised so far, newest first. -/
structure World where
  tally : U64 → Option state.Tally
  receipts : List state.Receipt
  hp : state.HaulPolicy
  finalized : List U64

def World.tallyOf (w : World) (k : U64) : state.Tally := (w.tally k).getD zeroTally

def upd (f : U64 → Option state.Tally) (k : U64) (v : state.Tally) : U64 → Option state.Tally :=
  fun j => if j = k then some v else f j

/-- Σ of the weights of the receipts for week `k` with choice `ch`. -/
def sumW : List state.Receipt → U64 → U8 → Nat
  | [], _, _ => 0
  | r :: rs, k, ch => (if r.week_index = k ∧ r.choice = ch then r.weight.val else 0) + sumW rs k ch

def HasReceipt (rs : List state.Receipt) (v : anchor_lang.Pubkey) (k : U64) : Prop :=
  ∃ r ∈ rs, r.voter = v ∧ r.week_index = k

/-- DESER: how the tally account finalize is handed relates to the stored tally. -/
def TallyLink (t : anchor_lang.AccountInfoData) : Option state.Tally → Prop
  | some tl => t.owner = VOTE_ID ∧ ∃ s,
      anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize state.Tally
        (alloc.vec.Vec.deref t.data) = ok (.Ok tl, s)
  | none => t.owner ≠ VOTE_ID

inductive Step : World → World → Prop
  /-- A successful `cast_vote`, at its own clock `c` (SEEDS, FRESH, ONCE). -/
  | cast (w : World) (ctx ctx' : CastCtx) (week : U64) (choice : U8) (c : anchor_lang.Clock)
      (htally : ctx.accounts.tally.data = w.tallyOf week)
      (hfresh : ¬ HasReceipt w.receipts ctx.accounts.voter.info.key week)
      (he : CastEff ctx ctx' week choice c) :
      Step w { w with tally := upd w.tally week ctx'.accounts.tally.data,
                      receipts := ctx'.accounts.receipt.data :: w.receipts }
  /-- A successful `finalize_week`, at its own clock `c` (SEEDS, DESER, SINGLE). -/
  | finalize (w : World) (ctx ctx' : FinCtx) (target : U64) (c : anchor_lang.Clock)
      (hhp : ctx.accounts.haul_policy.data = w.hp)
      (hlink : TallyLink ctx.accounts.tally (w.tally target))
      (he : FinEff ctx ctx' target c) :
      Step w { w with hp := ctx'.accounts.haul_policy.data, finalized := target :: w.finalized }

/-- The world right after the live `initialize` (`init_spec`): no tallies, no receipts. -/
def World.init (bump : U8) : World := ⟨fun _ => none, [], HP0 bump, []⟩

def Reachable (w : World) : Prop := ∃ b, Relation.ReflTransGen Step (World.init b) w

/-! ## The invariant -/

/-- (T) every week's tally counters are the sums of that week's receipts, per side, and a stored
    tally carries its own week; (R) receipts only ever have choice 0 or 1;
    (F) finalised weeks strictly decrease newest-first, and the HaulPolicy is either untouched
    (nothing finalised: effective 0, last 0) or records the newest one, `effective = last + 1`. -/
def VInv (w : World) : Prop :=
  (∀ k, (w.tallyOf k).weight_burn.val = sumW w.receipts k 0#u8 ∧
        (w.tallyOf k).weight_lp.val = sumW w.receipts k 1#u8) ∧
  (∀ k t, w.tally k = some t → t.week_index = k) ∧
  (∀ r ∈ w.receipts, r.choice = 0#u8 ∨ r.choice = 1#u8) ∧
  w.finalized.Pairwise (fun a b => b.val < a.val) ∧
  ((w.finalized = [] ∧ w.hp.effective_week.val = 0 ∧ w.hp.last_finalized_week.val = 0) ∨
   (∃ t rest, w.finalized = t :: rest ∧ w.hp.last_finalized_week = t ∧
      w.hp.effective_week.val = t.val + 1))

theorem init_vinv (b : U8) : VInv (World.init b) := by
  refine ⟨fun k => ?_, fun k t h => ?_, fun r hr => ?_, List.Pairwise.nil, Or.inl ⟨rfl, ?_, ?_⟩⟩
  · simp [World.init, World.tallyOf, zeroTally, sumW]
  · simp [World.init] at h
  · simp [World.init] at hr
  · simp [World.init, HP0]
  · simp [World.init, HP0]

theorem sumW_cons (r : state.Receipt) (rs : List state.Receipt) (k : U64) (ch : U8) :
    sumW (r :: rs) k ch = (if r.week_index = k ∧ r.choice = ch then r.weight.val else 0) +
      sumW rs k ch := rfl

theorem u8_0_ne_1 : (0#u8 : U8) ≠ 1#u8 := by decide

theorem cast_step_vinv (w : World) (ctx ctx' : CastCtx) (week : U64) (choice : U8)
    (c : anchor_lang.Clock) (hI : VInv w) (htally : ctx.accounts.tally.data = w.tallyOf week)
    (he : CastEff ctx ctx' week choice c) :
    VInv { w with tally := upd w.tally week ctx'.accounts.tally.data,
                  receipts := ctx'.accounts.receipt.data :: w.receipts } := by
  obtain ⟨hT, hW, hR, hP, hF⟩ := hI
  obtain ⟨weight, wb, wl, -, -, -, ha, ht, hr, -⟩ := he
  rw [htally] at ha
  refine ⟨fun k => ?_, fun k t hk => ?_, fun r hm => ?_, hP, hF⟩
  · simp only [World.tallyOf, upd, sumW_cons, hr]
    by_cases hk : k = week
    · subst hk
      obtain ⟨hb, hl⟩ := hT k
      simp only [World.tallyOf] at hb hl ha
      simp only [if_true, Option.getD_some, ht]
      rcases ha with ⟨rfl, hwb, hwl⟩ | ⟨rfl, hwl, hwb⟩
      · rw [hwl]; simp only [and_true, if_true, u8_0_ne_1, and_false, if_false]
        exact ⟨by omega, by omega⟩
      · rw [hwb]; simp only [and_true, if_true, u8_0_ne_1.symm, and_false, if_false]
        exact ⟨by omega, by omega⟩
    · have hk' : ¬ week = k := fun e => hk e.symm
      simp only [hk, if_false, hk', false_and, zero_add]
      exact hT k
  · simp only [upd] at hk
    by_cases hkw : k = week
    · subst hkw; simp only [if_true, Option.some.injEq] at hk; rw [← hk, ht]
    · simp only [hkw, if_false] at hk; exact hW k t hk
  · simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · rw [hr]; rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact hR r hm

theorem fin_step_vinv (w : World) (ctx ctx' : FinCtx) (target : U64) (c : anchor_lang.Clock)
    (hI : VInv w) (hhp : ctx.accounts.haul_policy.data = w.hp) (he : FinEff ctx ctx' target c) :
    VInv { w with hp := ctx'.accounts.haul_policy.data, finalized := target :: w.finalized } := by
  obtain ⟨hT, hW, hR, hP, hF⟩ := hI
  obtain ⟨wk, wb, wl, eff, -, -, hg, -, heff, hp', -⟩ := he
  rw [hhp] at hg hp'
  refine ⟨hT, hW, hR, ?_, Or.inr ⟨target, w.finalized, rfl, by rw [hp']; rfl,
    by rw [hp']; exact heff⟩⟩
  refine List.Pairwise.cons (fun b hb => ?_) hP
  rcases hF with ⟨he0, -, -⟩ | ⟨t, rest, hfin, hlast, heff0⟩
  · rw [he0] at hb; simp at hb
  · have hlt : t.val < target.val := by
      rcases hg with h0 | h0
      · omega
      · rw [hlast] at h0; exact h0
    rw [hfin] at hb hP
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hlt
    · have := List.rel_of_pairwise_cons hP hb; omega

theorem step_vinv (w w' : World) (hI : VInv w) (hs : Step w w') : VInv w' := by
  cases hs with
  | cast ctx ctx' week choice c htally _ he => exact cast_step_vinv w ctx ctx' week choice c hI htally he
  | finalize ctx ctx' target c hhp _ he => exact fin_step_vinv w ctx ctx' target c hI hhp he

/-- **The invariant holds in every reachable state.** -/
theorem vinv_forever (w : World) (hw : Reachable w) : VInv w := by
  obtain ⟨b, hr⟩ := hw
  induction hr with
  | refl => exact init_vinv b
  | tail _ hs ih => exact step_vinv _ _ ih hs

/-! ## Target 94: tally = Σ receipts; counters only grow; a receipt never changes -/

/-- **94 (a).** In every reachable state, each week's tally counters equal the sums of that week's
    receipts, per side (an absent tally reads as zero, matching an empty sum). -/
theorem tally_eq_sum_receipts (w : World) (hw : Reachable w) (k : U64) :
    (w.tallyOf k).weight_burn.val = sumW w.receipts k 0#u8 ∧
    (w.tallyOf k).weight_lp.val = sumW w.receipts k 1#u8 :=
  (vinv_forever w hw).1 k

/-- **94 (b).** No step lowers any week's counters. -/
theorem counters_grow (w w' : World) (hs : Step w w') (k : U64) :
    (w.tallyOf k).weight_burn.val ≤ (w'.tallyOf k).weight_burn.val ∧
    (w.tallyOf k).weight_lp.val ≤ (w'.tallyOf k).weight_lp.val := by
  cases hs with
  | cast ctx ctx' week choice c htally _ he =>
    obtain ⟨weight, wb, wl, -, -, -, ha, ht, -⟩ := he
    rw [htally] at ha
    simp only [World.tallyOf, upd]
    by_cases hk : k = week
    · subst hk; simp only [if_true, Option.getD_some, ht]
      simp only [World.tallyOf] at ha
      rcases ha with ⟨-, hwb, hwl⟩ | ⟨-, hwl, hwb⟩
      · rw [hwl]; exact ⟨by omega, le_refl _⟩
      · rw [hwb]; exact ⟨le_refl _, by omega⟩
    · simp [hk]
  | finalize => exact ⟨le_refl _, le_refl _⟩

/-- **94 (b), any run.** -/
theorem counters_grow_run (w w' : World) (hr : Relation.ReflTransGen Step w w') (k : U64) :
    (w.tallyOf k).weight_burn.val ≤ (w'.tallyOf k).weight_burn.val ∧
    (w.tallyOf k).weight_lp.val ≤ (w'.tallyOf k).weight_lp.val := by
  induction hr with
  | refl => exact ⟨le_refl _, le_refl _⟩
  | tail _ hs ih =>
    have := counters_grow _ _ hs k; exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩

/-- **94 (c).** Receipts are never changed or removed: every step only prepends. -/
theorem receipts_kept (w w' : World) (hr : Relation.ReflTransGen Step w w') :
    w.receipts <:+ w'.receipts := by
  induction hr with
  | refl => exact List.suffix_refl _
  | tail _ hs ih =>
    cases hs with
    | cast => exact ih.trans (List.suffix_cons _ _)
    | finalize => exact ih

/-! ## Target 96: finalised at most once, `last_finalized_week` only rises, skipped weeks stay
    skipped, week W governs W + 1 -/

/-- **96 (a).** In any run, no week is finalised twice (the log of finalised targets has no
    repeats; it is strictly decreasing newest-first). -/
theorem finalized_at_most_once (w : World) (hw : Reachable w) : w.finalized.Nodup := by
  have hP := (vinv_forever w hw).2.2.2.1
  refine hP.imp (fun {a b} h e => ?_)
  rw [e] at h; omega

/-- A finalize step from a reachable state finalises a week strictly above every week finalised
    before. -/
theorem fin_target_above (w : World) (hI : VInv w) (ctx ctx' : FinCtx) (target : U64)
    (c : anchor_lang.Clock) (hhp : ctx.accounts.haul_policy.data = w.hp)
    (he : FinEff ctx ctx' target c) : ∀ b ∈ w.finalized, b.val < target.val := by
  have hV := fin_step_vinv w ctx ctx' target c hI hhp he
  have := hV.2.2.2.1
  simp only [List.pairwise_cons] at this
  exact this.1

/-- **96 (b).** `last_finalized_week` never decreases, and rises strictly on every finalize after
    the first. -/
theorem last_finalized_rises (w w' : World) (hI : VInv w) (hs : Step w w') :
    w.hp.last_finalized_week.val ≤ w'.hp.last_finalized_week.val ∧
    (w'.finalized ≠ w.finalized → w.finalized ≠ [] →
      w.hp.last_finalized_week.val < w'.hp.last_finalized_week.val) := by
  cases hs with
  | cast => exact ⟨le_refl _, fun h => absurd rfl h⟩
  | finalize ctx ctx' target c hhp _ he =>
    have hab := fin_target_above w hI ctx ctx' target c hhp he
    obtain ⟨wk, wb, wl, eff, -, -, -, -, -, hp', -⟩ := he
    rw [hhp] at hp'
    simp only [hp', HPFinal]
    rcases hI.2.2.2.2 with ⟨h0, -, hl0⟩ | ⟨t, rest, hfin, hlast, -⟩
    · exact ⟨by omega, fun _ hne => absurd h0 hne⟩
    · have := hab t (by rw [hfin]; simp)
      rw [hlast]; exact ⟨le_of_lt this, fun _ _ => this⟩

/-- **96 (b), any run.** -/
theorem last_finalized_monotone (w w' : World) (hw : Reachable w)
    (hr : Relation.ReflTransGen Step w w') :
    w.hp.last_finalized_week.val ≤ w'.hp.last_finalized_week.val := by
  induction hr with
  | refl => exact le_refl _
  | @tail u u' hr' hs ih =>
    have hI : VInv u := by
      obtain ⟨b, h0⟩ := hw; exact vinv_forever _ ⟨b, h0.trans hr'⟩
    exact ih.trans (last_finalized_rises _ _ hI hs).1

/-- The finalised log only grows. -/
theorem finalized_kept (w w' : World) (hr : Relation.ReflTransGen Step w w') :
    w.finalized <:+ w'.finalized := by
  induction hr with
  | refl => exact List.suffix_refl _
  | tail _ hs ih =>
    cases hs with
    | cast => exact ih
    | finalize => exact ih.trans (List.suffix_cons _ _)

/-- **96 (c).** A skipped week stays skipped: once a later week has been finalised, a week below
    it that was not finalised is never finalised in any continuation. -/
theorem skipped_never_finalized (w w' : World) (hw : Reachable w)
    (hr : Relation.ReflTransGen Step w w') (k : U64) (hne : w.finalized ≠ [])
    (hk : k.val < w.hp.last_finalized_week.val) (hnot : k ∉ w.finalized) :
    k ∉ w'.finalized := by
  induction hr with
  | refl => exact hnot
  | @tail u u' hr' hs ih =>
    have hIu : VInv u := by obtain ⟨b, h0⟩ := hw; exact vinv_forever _ ⟨b, h0.trans hr'⟩
    have hmono := last_finalized_monotone w u hw hr'
    cases hs with
    | cast => exact ih
    | finalize ctx ctx' target c hhp _ he =>
      intro hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · -- u has finalised something (w had, and the log only grows), so target > u's last ≥ k.
        have hune : u.finalized ≠ [] := by
          intro h0
          have hsuf := finalized_kept w u hr'
          rw [h0] at hsuf; exact hne (List.eq_nil_of_suffix_nil hsuf)
        rcases hIu.2.2.2.2 with ⟨h0, -⟩ | ⟨t, rest, hfin, hlast, -⟩
        · exact hune h0
        · have := fin_target_above u hIu ctx ctx' k c hhp he t (by rw [hfin]; simp)
          rw [← hlast] at this; omega
      · exact ih hm

/-- **96 (d).** Finalising week W makes W + 1 the effective week (W governs W + 1). -/
theorem week_governs_next (w w' : World) (ctx ctx' : FinCtx) (target : U64) (c : anchor_lang.Clock)
    (he : FinEff ctx ctx' target c)
    (hw' : w' = { w with hp := ctx'.accounts.haul_policy.data, finalized := target :: w.finalized }) :
    w'.hp.effective_week.val = target.val + 1 ∧ w'.hp.last_finalized_week = target := by
  obtain ⟨wk, wb, wl, eff, -, -, -, -, heff, hp', -⟩ := he
  subst hw'; simp only [hp', HPFinal]; exact ⟨heff, trivial⟩

end FffProofs.Vote
