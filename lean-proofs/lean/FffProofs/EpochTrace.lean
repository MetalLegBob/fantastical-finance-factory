/- The epoch state machine over whole runs (targets 32, 38, 58, 59, 62, 63, 64, 65, 72, 73,
   and the first half of 60, finished in EpochFinish.lean).

   A run starts from `initialize_epoch_state` and then takes any sequence of steps. Each step is
   the relation that a LIVE handler's success implies (EpochSteps.lean / EpochArb.lean:
   `*_ok_inv`), with its own clock slot, its own ArbConfig and its own payer/accounts: nothing
   ties one step's slot to the next one (no clock monotonicity is assumed).

   Assumptions, all explicit:
   * `key` (the EpochState PDA address) is the same at every step: Anchor's `seeds`
     constraint (not in the model).
   * CF (Carnage side, not in this model): `execute_carnage[_atomic]` and `expire_carnage`
     either change nothing (the atomic no-op) or require `carnage_pending` and only clear the
     five Carnage fields (execute also sets `last_carnage_epoch`). Read off
     carnage_execution.rs:387-392, expire_carnage.rs:97-101, execute_carnage_atomic.rs:208-210
     at 09fa2c6fc; the Carnage batch proves the expire half on live code (`expire_ok`).
   * `force_carnage` is compiled only with the `devnet` feature (lib.rs:306) and is excluded.
   * The ArbConfig handlers never touch EpochState (they do not take it as an account).

   Ghost state records which epochs were finalised (consume / terminal call Staking's
   `update_cumulative`), which epochs were opened by a trigger (each pays the bounty at most
   once) and every VRF request's `(epoch, attempt)`. -/
import FffProofs.EpochSteps
import FffProofs.EpochSmTax
import FffProofs.CarnageCap
import FffProofs.EpochArb
open Aeneas Aeneas.Std Result fff_epoch_sm

namespace FffProofs.EpochSm

open FffProofs.EpochSmTax (IsLow IsHigh)

theorem ck32 (x y z : U32) (h : U32.checked_add x y = some z) : z.val = x.val + y.val := by
  have := U32.checked_add_bv_spec x y
  rw [h] at this; exact this.2.1

theorem ck8 (x y z : U8) (h : U8.checked_add x y = some z) : z.val = x.val + y.val := by
  have := U8.checked_add_bv_spec x y
  rw [h] at this; exact this.2.1

/-! ## Targets 69 and 70 along a run of ArbConfig handlers -/

/-- One successful ArbConfig-writing handler call. The other Epoch handlers leave ArbConfig
    unchanged (`trig_ok_inv`, `retry_ok_inv`, `set_pause_ok_inv`, `clear_pause_ok_inv`; consume
    and terminal take it read-only). -/
inductive ArbStep : AC → AC → Prop
  | upd (ctx ctx' : UpdArbCtx) (g : instructions.update_arb_config.UpdateArbConfigArgs) :
      instructions.update_arb_config.handler ctx g = ok (.Ok (), ctx') →
      ArbStep ctx.accounts.arb_config.data ctx'.accounts.arb_config.data
  | acc (ctx ctx' : AccArbCtx) :
      instructions.accept_arb_config_authority.handler ctx = ok (.Ok (), ctx') →
      ArbStep ctx.accounts.arb_config.data ctx'.accounts.arb_config.data

/-- Reachable ArbConfig: created by `initialize_arb_config` (payer not the all-zero key, which
    no one can sign for) and then changed by any sequence of update / accept calls. -/
def ArbReach (a : AC) : Prop :=
  ∃ (ctx ctx' : InitArbCtx) (wa wb : anchor_lang.Pubkey) (ps len : U64) (pa pt : anchor_lang.Pubkey),
    ctx.accounts.payer.info.key ≠ zeroKey ∧
    instructions.initialize_arb_config.handler ctx wa wb ps len pa pt = ok (.Ok (), ctx') ∧
    Relation.ReflTransGen ArbStep ctx'.accounts.arb_config.data a

/-- Target 69 along a run. Every reachable ArbConfig satisfies its bounds, has no zero role
    and keeps its roles distinct (wallet_a = wallet_b allowed). -/
theorem arb_reach_inv {a : AC} (h : ArbReach a) : ArbInv a := by
  obtain ⟨ctx, ctx', wa, wb, ps, len, pa, pt, hp, hi, hr⟩ := h
  have h0 := (init_arb_inv ctx ctx' wa wb ps len pa pt hp hi).1
  induction hr with
  | refl => exact h0
  | tail _ hst ih =>
    cases hst with
    | upd c c' g hu => exact (update_arb_inv c c' g hu).1
    | acc c c' hc => exact (accept_arb_inv c c' ih hc).1

/-- Target 70 along a run. A step that changes the authority is an accept, by the pending key,
    which was non-zero; the new authority is never the zero key. -/
theorem authority_changes_only_by_accept {a a' : AC} (hI : ArbInv a) (h : ArbStep a a')
    (hne : a'.authority ≠ a.authority) :
    a'.authority = a.pending_authority ∧ a.pending_authority ≠ zeroKey ∧ a'.authority ≠ zeroKey := by
  cases h with
  | upd c c' g hu => exact absurd (update_arb_inv c c' g hu).2 hne
  | acc c c' hc =>
    obtain ⟨hp, -, -, -⟩ := accept_arb_ok_inv c c' hc
    obtain ⟨hi', ha, -⟩ := accept_arb_inv c c' hI hc
    exact ⟨ha, hp, hi'.2.1⟩

/-- Assumption CF: what a Carnage execution or expiry can do to EpochState. -/
def CarnageClear (s s' : ES) : Prop :=
  s' = s ∨ (s.carnage_pending = true ∧ ∃ lce : U32, s' = { s with
    carnage_pending := false, carnage_action := 0#u8, carnage_generation := 0#u32,
    carnage_deadline_slot := 0#u64, carnage_lock_slot := 0#u64, last_carnage_epoch := lce })

/-- EpochState plus ghost history. -/
structure G where
  es : ES
  fin : List Nat
  trig : List (Nat × Nat)
  reqs : List (Nat × Nat)

/-- One step of a run. Every constructor is implied by a successful live handler call
    (bridges at the end of this file). -/
inductive GStep (key : anchor_lang.Pubkey) : G → G → Prop
  | trig (g : G) (slot : U64) (a : AC) (payer rkey : anchor_lang.Pubkey) (s' : ES) :
      ArbReach a → TrigStep slot a payer rkey key g.es s' →
      GStep key g ⟨s', g.fin, (s'.current_epoch.val, slot.val) :: g.trig,
        (s'.current_epoch.val, 1) :: g.reqs⟩
  | retry (g : G) (slot : U64) (a : AC) (payer rkey : anchor_lang.Pubkey) (s' : ES) :
      RetryStep slot a payer rkey key g.es s' →
      GStep key g ⟨s', g.fin, g.trig, (s'.current_epoch.val, s'.vrf_attempts.val) :: g.reqs⟩
  | cons (g : G) (slot ps held : U64) (racct : anchor_lang.AccountInfoData) (s' : ES) :
      ConsumeStep slot ps held key racct g.es s' →
      GStep key g ⟨s', g.es.current_epoch.val :: g.fin, g.trig, g.reqs⟩
  | term (g : G) (slot : U64) (s' : ES) :
      TermStep slot g.es s' → GStep key g ⟨s', g.es.current_epoch.val :: g.fin, g.trig, g.reqs⟩
  | act (g : G) (slot : U64) (s' : ES) : ActStep slot g.es s' → GStep key g ⟨s', g.fin, g.trig, g.reqs⟩
  | setP (g : G) : GStep key g ⟨{ g.es with trading_paused := true }, g.fin, g.trig, g.reqs⟩
  | clrP (g : G) : GStep key g ⟨{ g.es with trading_paused := false }, g.fin, g.trig, g.reqs⟩
  | carn (g : G) (s' : ES) : CarnageClear g.es s' → GStep key g ⟨s', g.fin, g.trig, g.reqs⟩

def g0 (s : ES) (slot : U64) (bump : U8) : G := ⟨initES s slot bump, [], [], []⟩

/-- Reachable: some run from `initialize_epoch_state`. -/
def Reach (key : anchor_lang.Pubkey) (g : G) : Prop :=
  ∃ s slot bump, Relation.ReflTransGen (GStep key) (g0 s slot bump) g

/-- Target 31's pattern on the four stored rates (cheap side 0 = CRIME, 1 = FRAUD). -/
def RatesInv (s : ES) : Prop :=
  (s.cheap_side = 0#u8 ∧ IsLow s.crime_buy_tax_bps ∧ IsHigh s.crime_sell_tax_bps ∧
     IsHigh s.fraud_buy_tax_bps ∧ IsLow s.fraud_sell_tax_bps) ∨
  (s.cheap_side = 1#u8 ∧ IsLow s.fraud_buy_tax_bps ∧ IsHigh s.fraud_sell_tax_bps ∧
     IsHigh s.crime_buy_tax_bps ∧ IsLow s.crime_sell_tax_bps)

/-- While a VRF generation is pending: 1-3 requests; the latest request's 300-slot reveal
    window ends before the 1,200-slot limit; the first request is at the generation start;
    later ones are at least 301 slots after it. -/
def VrfInv (s : ES) : Prop :=
  1 ≤ s.vrf_attempts.val ∧ s.vrf_attempts.val ≤ 3 ∧
  s.vrf_request_slot.val + 300 < s.vrf_transition_start_slot.val + 1200 ∧
  (s.vrf_attempts.val = 1 → s.vrf_request_slot = s.vrf_transition_start_slot) ∧
  (2 ≤ s.vrf_attempts.val → s.vrf_transition_start_slot.val + 301 ≤ s.vrf_request_slot.val)

structure Inv (g : G) : Prop where
  sv : g.es.safety_version = 1#u8
  ph1 : g.es.vrf_pending = true ↔ g.es.taxes_confirmed = false
  ph2 : g.es.vrf_pending = true → g.es.carnage_pending = false
  rates : RatesInv g.es
  vrf : g.es.vrf_pending = true → VrfInv g.es
  carn : g.es.carnage_pending = true → g.es.carnage_generation = g.es.current_epoch ∧
    g.es.carnage_deadline_slot.val ≤ g.es.vrf_transition_start_slot.val + 1499
  fin : ∀ e ∈ g.fin, e < g.es.current_epoch.val ∨
    (e = g.es.current_epoch.val ∧ g.es.vrf_pending = false)
  finNd : g.fin.Nodup
  trig : ∀ p ∈ g.trig, p.1 ≤ g.es.current_epoch.val
  trigNd : (g.trig.map Prod.fst).Nodup
  reqs : ∀ p ∈ g.reqs, p.1 < g.es.current_epoch.val ∨
    (p.1 = g.es.current_epoch.val ∧ p.2 ≤ g.es.vrf_attempts.val)
  reqsNd : g.reqs.Nodup
  /-- The newest trigger opened the current epoch, at the current epoch start slot. -/
  trigHead : ∀ p ∈ g.trig.head?, p.1 = g.es.current_epoch.val ∧ p.2 = g.es.epoch_start_slot.val
  /-- Consecutive triggers (newest first) are at least 150 slots apart. -/
  trigChain : g.trig.IsChain (fun a b => b.2 + 150 ≤ a.2)

theorem inv_g0 (s : ES) (slot : U64) (bump : U8) : Inv (g0 s slot bump) where
  sv := rfl
  ph1 := by simp [g0, initES]
  ph2 := by simp [g0, initES]
  rates := Or.inl ⟨rfl, by simp [g0, initES, IsLow], by simp [g0, initES, IsHigh],
    by simp [g0, initES, IsHigh], by simp [g0, initES, IsLow]⟩
  vrf := by simp [g0, initES]
  carn := by simp [g0, initES]
  fin := by simp [g0]
  finNd := by simp [g0]
  trig := by simp [g0]
  trigNd := by simp [g0]
  reqs := by simp [g0]
  reqsNd := by simp [g0]
  trigHead := by simp [g0]
  trigChain := by simp [g0]

/-! ## Each step keeps the invariant -/

theorem inv_trig {key : anchor_lang.Pubkey} {g : G} {slot : U64} {a : AC}
    {payer rkey : anchor_lang.Pubkey} {s' : ES} (hI : Inv g) (ha : ArbInv a)
    (h : TrigStep slot a payer rkey key g.es s') :
    Inv ⟨s', g.fin, (s'.current_epoch.val, slot.val) :: g.trig,
      (s'.current_epoch.val, 1) :: g.reqs⟩ := by
  obtain ⟨⟨-, hdue⟩, -, hp, ht, hc, next, seed, pe, hn, -, -, -, rfl⟩ := h
  have hv : next.val = g.es.current_epoch.val + 1 := by simpa using ck32 _ _ _ hn
  have hlen : 150 ≤ a.epoch_length_slots.val := ha.1.2.1
  obtain ⟨sv, ph1, ph2, rates, vrf, carn, fin, finNd, trig, trigNd, reqs, reqsNd, tH, tC⟩ := hI
  refine ⟨sv, by simp, by simp [hc], rates, fun _ => ?_, by simp [hc], ?_, finNd, ?_, ?_, ?_, ?_,
    by simp, ?_⟩
  · simp [VrfInv]
  · intro e he; rcases fin e he with h1 | ⟨h1, -⟩ <;> left <;> simp <;> omega
  · intro p hp'; simp at hp'; rcases hp' with rfl | hp'
    · simp
    · have := trig p hp'; simp; omega
  · rw [List.map_cons]
    refine List.nodup_cons.2 ⟨fun hm => ?_, trigNd⟩
    obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hm
    have := trig q hq; simp at hq1; omega
  · intro p hp; simp at hp; rcases hp with rfl | hp
    · simp
    · rcases reqs p hp with h1 | ⟨h1, -⟩ <;> left <;> simp <;> omega
  · refine List.nodup_cons.2 ⟨fun hm => ?_, reqsNd⟩
    rcases reqs _ hm with h1 | ⟨h1, -⟩ <;> simp at h1 <;> omega
  · refine List.isChain_cons.2 ⟨fun q hq => ?_, tC⟩
    have := (tH q hq).2; simp; omega

theorem inv_retry {key : anchor_lang.Pubkey} {g : G} {slot : U64} {a : AC}
    {payer rkey : anchor_lang.Pubkey} {s' : ES} (hI : Inv g)
    (h : RetryStep slot a payer rkey key g.es s') :
    Inv ⟨s', g.fin, g.trig, (s'.current_epoch.val, s'.vrf_attempts.val) :: g.reqs⟩ := by
  obtain ⟨⟨hp, -, h300, -, h3, -, ⟨-, -, hw⟩, -⟩, next, seed, hn, -, -, rfl⟩ := h
  have hv : next.val = g.es.vrf_attempts.val + 1 := by simpa using ck8 _ _ _ hn
  obtain ⟨sv, ph1, ph2, rates, vrf, carn, fin, finNd, trig, trigNd, reqs, reqsNd, tH, tC⟩ := hI
  obtain ⟨v1, v2, v3, v4, v5⟩ := vrf hp
  refine ⟨sv, by simpa using ph1, by simpa using ph2, rates, fun _ => ?_, by simpa using carn,
    by simpa using fin, finNd, by simpa using trig, trigNd, ?_, ?_, by simpa using tH, tC⟩
  · refine ⟨by simp; omega, by simp; omega, by simp; omega, by simp; omega, fun _ => ?_⟩
    simp
    by_cases h1 : g.es.vrf_attempts.val = 1
    · have := v4 h1; rw [this] at h300; omega
    · have := v5 (by omega); omega
  · intro p hp; simp at hp; rcases hp with rfl | hp
    · simp
    · rcases reqs p hp with h1 | ⟨h1, h2⟩
      · left; simpa using h1
      · right; simp; omega
  · refine List.nodup_cons.2 ⟨fun hm => ?_, reqsNd⟩
    rcases reqs _ hm with h1 | ⟨h1, h2⟩
    · simp at h1
    · simp at h2; omega

theorem reason_none_age {slot ts req : U64} {att : U8}
    (h : helpers.vrf.terminal_vrf_reason slot ts req att = ok none) :
    slot.val - ts.val < 1200 ∧ ¬ (3 ≤ att.val ∧ 300 < slot.val - req.val) := by
  rw [terminal_vrf_reason_eq] at h
  split_ifs at h with h1 h2 <;> simp at h
  exact ⟨by omega, h2⟩

theorem rates_of_derive {v : Array U8 32#usize} {tok : fff_epoch_sm.state.enums.TokenSm}
    {tc : TaxCfg} (hd : helpers.tax_derivation.derive_taxes v tok = ok tc) (s : ES) :
    RatesInv { s with
      cheap_side := tokU8 tc.cheap_side,
      crime_buy_tax_bps := tc.crime_buy_tax_bps, crime_sell_tax_bps := tc.crime_sell_tax_bps,
      fraud_buy_tax_bps := tc.fraud_buy_tax_bps, fraud_sell_tax_bps := tc.fraud_sell_tax_bps } := by
  obtain ⟨x, hx, hP⟩ := spec_eq_ok (FffProofs.EpochSmTax.one_low_one_high v tok)
  rw [hd] at hx; simp at hx; subst hx
  obtain ⟨hC, hF⟩ := hP
  cases hcs : tc.cheap_side
  · obtain ⟨a, b, c, d⟩ := hC hcs
    exact Or.inl ⟨by simp [tokU8], a, b, c, d⟩
  · obtain ⟨a, b, c, d⟩ := hF hcs
    exact Or.inr ⟨by simp [tokU8], a, b, c, d⟩

theorem inv_cons {key : anchor_lang.Pubkey} {g : G} {slot ps held : U64}
    {racct : anchor_lang.AccountInfoData} {s' : ES} (hI : Inv g)
    (h : ConsumeStep slot ps held key racct g.es s') :
    Inv ⟨s', g.es.current_epoch.val :: g.fin, g.trig, g.reqs⟩ := by
  obtain ⟨hp, -, htr, -, seed, -, d, rnd, -, -, -, -, v, tok, tc, pe, -, hd, -, hcar⟩ := h
  have hage := (reason_none_age htr).1
  have hR := rates_of_derive hd g.es
  obtain ⟨sv, ph1, ph2, rates, vrf, carn, fin, finNd, trig, trigNd, reqs, reqsNd, tH, tC⟩ := hI
  have hfin : ∀ e ∈ g.es.current_epoch.val :: g.fin, e < g.es.current_epoch.val ∨
      (e = g.es.current_epoch.val ∧ False = False) := by
    intro e he; simp at he; rcases he with rfl | he
    · simp
    · rcases fin e he with h1 | ⟨-, h2⟩
      · exact Or.inl h1
      · simp [hp] at h2
  have hnd : (g.es.current_epoch.val :: g.fin).Nodup := by
    refine List.nodup_cons.2 ⟨fun hm => ?_, finNd⟩
    rcases fin _ hm with h1 | ⟨-, h2⟩
    · omega
    · simp [hp] at h2
  rcases hcar with ⟨-, act, tgt, dl, lk, -, -, hdl, -, rfl⟩ | ⟨-, rfl⟩
  · have hdv := (ck_add_some _ _ _ hdl).1
    refine ⟨sv, by simp [consumeBase], by simp [consumeBase], ?_, by simp [consumeBase],
      fun _ => ⟨by simp [consumeBase], ?_⟩, ?_, hnd, by simpa [consumeBase] using trig, trigNd,
      by simpa [consumeBase] using reqs, reqsNd, by simpa [consumeBase] using tH, tC⟩
    · simpa [consumeBase, RatesInv] using hR
    · simp [consumeBase]; simp at hdv; omega
    · simpa [consumeBase] using hfin
  · refine ⟨sv, by simp [consumeBase], by simp [consumeBase], ?_, by simp [consumeBase],
      by simp [consumeBase], ?_, hnd, by simpa [consumeBase] using trig, trigNd,
      by simpa [consumeBase] using reqs, reqsNd, by simpa [consumeBase] using tH, tC⟩
    · simpa [consumeBase, RatesInv] using hR
    · simpa [consumeBase] using hfin

theorem fin_add {g : G} (hI : Inv g) (hp : g.es.vrf_pending = true) :
    (∀ e ∈ g.es.current_epoch.val :: g.fin, e ≤ g.es.current_epoch.val) ∧
    (g.es.current_epoch.val :: g.fin).Nodup := by
  refine ⟨fun e he => ?_, List.nodup_cons.2 ⟨fun hm => ?_, hI.finNd⟩⟩
  · simp at he; rcases he with rfl | he
    · exact le_refl _
    · rcases hI.fin e he with h1 | ⟨h1, -⟩ <;> omega
  · rcases hI.fin _ hm with h1 | ⟨-, h2⟩
    · omega
    · simp [hp] at h2

theorem inv_term {g : G} {slot : U64} {s' : ES} (hI : Inv g)
    (h : TermStep slot g.es s') :
    Inv ⟨s', g.es.current_epoch.val :: g.fin, g.trig, g.reqs⟩ := by
  obtain ⟨hp, -, -, r, -, rfl⟩ := h
  obtain ⟨hf, hnd⟩ := fin_add hI hp
  obtain ⟨sv, ph1, ph2, rates, vrf, carn, fin, finNd, trig, trigNd, reqs, reqsNd, tH, tC⟩ := hI
  refine ⟨sv, by simp, by simp, by simpa [RatesInv] using rates, by simp, by simp, ?_, hnd,
    by simpa using trig, trigNd, by simpa using reqs, reqsNd, by simpa using tH, tC⟩
  intro e he; have := hf e he; simp; omega

theorem inv_act {g : G} {slot : U64} {s' : ES} (hI : Inv g)
    (h : ActStep slot g.es s') : False := by
  have := h.1; rw [hI.sv] at this; simp at this

theorem inv_pause {g : G} (b : Bool) (hI : Inv g) :
    Inv ⟨{ g.es with trading_paused := b }, g.fin, g.trig, g.reqs⟩ := by
  obtain ⟨sv, ph1, ph2, rates, vrf, carn, fin, finNd, trig, trigNd, reqs, reqsNd, tH, tC⟩ := hI
  exact ⟨sv, ph1, ph2, rates, vrf, carn, fin, finNd, trig, trigNd, reqs, reqsNd, tH, tC⟩

theorem inv_carn {g : G} {s' : ES} (hI : Inv g) (h : CarnageClear g.es s') :
    Inv ⟨s', g.fin, g.trig, g.reqs⟩ := by
  rcases h with rfl | ⟨hc, lce, rfl⟩
  · exact hI
  obtain ⟨sv, ph1, ph2, rates, vrf, carn, fin, finNd, trig, trigNd, reqs, reqsNd, tH, tC⟩ := hI
  have hnp : g.es.vrf_pending = false := by
    cases hv : g.es.vrf_pending
    · rfl
    · have := ph2 hv; rw [hc] at this; simp at this
  refine ⟨sv, by simpa using ph1, by simp, by simpa [RatesInv] using rates, by simp [hnp],
    by simp, by simpa using fin, finNd, by simpa using trig, trigNd, by simpa using reqs, reqsNd,
    by simpa using tH, tC⟩

theorem inv_step {key : anchor_lang.Pubkey} {g g' : G} (hI : Inv g) (h : GStep key g g') :
    Inv g' := by
  cases h with
  | trig _ _ _ _ _ ha hs => exact inv_trig hI (arb_reach_inv ha) hs
  | retry _ _ _ _ _ hs => exact inv_retry hI hs
  | cons _ _ _ _ _ hs => exact inv_cons hI hs
  | term _ _ hs => exact inv_term hI hs
  | act _ _ hs => exact (inv_act hI hs).elim
  | setP => exact inv_pause true hI
  | clrP => exact inv_pause false hI
  | carn _ hs => exact inv_carn hI hs

/-- Every reachable state satisfies `Inv`. -/
theorem reach_inv {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) : Inv g := by
  obtain ⟨s, slot, bump, hr⟩ := h
  induction hr with
  | refl => exact inv_g0 s slot bump
  | tail _ hst ih => exact inv_step ih hst

/-! ## Target 59: phases exclude each other -/

/-- Target 59. In every reachable state: a pending VRF means taxes are unconfirmed and no
    Carnage is pending; a pending Carnage means no VRF is pending. -/
theorem phase_exclusion {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) :
    (g.es.vrf_pending = true → g.es.taxes_confirmed = false ∧ g.es.carnage_pending = false) ∧
    (g.es.carnage_pending = true → g.es.vrf_pending = false) := by
  have hI := reach_inv h
  refine ⟨fun hp => ⟨hI.ph1.1 hp, hI.ph2 hp⟩, fun hc => ?_⟩
  cases hv : g.es.vrf_pending
  · rfl
  · have := hI.ph2 hv; rw [hc] at this; simp at this

/-! ## Targets 32 and 73: the stored rates -/

theorem low_bounds {x : U16} (h : IsLow x) : 100 ≤ x.val ∧ x.val ≤ 400 := by
  unfold IsLow at h; omega
theorem high_bounds {x : U16} (h : IsHigh x) : 1100 ≤ x.val ∧ x.val ≤ 1400 := by
  unfold IsHigh at h; omega

/-- Target 32. In every reachable EpochState the four stored rates follow target 31's pattern
    (one LOW and one HIGH per token, the cheap token LOW buy / HIGH sell), so Carnage's
    friction input `buy + sell + 2 × 100` (`FffProofs.Carnage.friction`, the live
    `carnage_friction_bps`) is in [1400, 2000] bps for both tokens. -/
theorem rates_reachable {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) :
    RatesInv g.es ∧
    (1400 ≤ FffProofs.Carnage.friction g.es.crime_buy_tax_bps.val g.es.crime_sell_tax_bps.val ∧
      FffProofs.Carnage.friction g.es.crime_buy_tax_bps.val g.es.crime_sell_tax_bps.val ≤ 2000) ∧
    (1400 ≤ FffProofs.Carnage.friction g.es.fraud_buy_tax_bps.val g.es.fraud_sell_tax_bps.val ∧
      FffProofs.Carnage.friction g.es.fraud_buy_tax_bps.val g.es.fraud_sell_tax_bps.val ≤ 2000) := by
  have hR := (reach_inv h).rates
  refine ⟨hR, ?_⟩
  unfold FffProofs.Carnage.friction
  rcases hR with ⟨-, a, b, c, d⟩ | ⟨-, a, b, c, d⟩
  · have := low_bounds a; have := high_bounds b; have := high_bounds c; have := low_bounds d
    omega
  · have := low_bounds a; have := high_bounds b; have := high_bounds c; have := low_bounds d
    omega

/-- Target 73. Terminal fallback keeps the cheap side and all four rates, schedules no
    Carnage (pending false, action None), and so keeps target 32's invariant. -/
theorem term_keeps_rates {slot : U64} {s s' : ES} (h : TermStep slot s s') :
    s'.cheap_side = s.cheap_side ∧ s'.crime_buy_tax_bps = s.crime_buy_tax_bps ∧
    s'.crime_sell_tax_bps = s.crime_sell_tax_bps ∧ s'.fraud_buy_tax_bps = s.fraud_buy_tax_bps ∧
    s'.fraud_sell_tax_bps = s.fraud_sell_tax_bps ∧ s'.low_tax_bps = s.low_tax_bps ∧
    s'.high_tax_bps = s.high_tax_bps ∧ s'.carnage_pending = false ∧ s'.carnage_action = 0#u8 ∧
    (RatesInv s → RatesInv s') := by
  obtain ⟨-, -, -, r, -, rfl⟩ := h
  simp only [RatesInv, and_self, imp_self]

/-! ## Target 38: who writes the rates -/

def rates4 (s : ES) : U16 × U16 × U16 × U16 :=
  (s.crime_buy_tax_bps, s.crime_sell_tax_bps, s.fraud_buy_tax_bps, s.fraud_sell_tax_bps)

/-- Target 38. Along a run, every step other than `consume_randomness` leaves the four rate
    fields unchanged (and `initialize_epoch_state` is the run's start). The ArbConfig handlers
    do not take EpochState at all. -/
theorem rates_frame {key : anchor_lang.Pubkey} {g g' : G} (h : GStep key g g') :
    rates4 g'.es = rates4 g.es ∨
      ∃ slot ps held racct, ConsumeStep slot ps held key racct g.es g'.es := by
  cases h with
  | trig _ _ _ _ _ _ hs => obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hs; left; rfl
  | retry _ _ _ _ _ hs => obtain ⟨-, -, -, -, -, -, rfl⟩ := hs; left; rfl
  | cons _ _ _ _ _ hs => exact Or.inr ⟨_, _, _, _, hs⟩
  | term _ _ hs => obtain ⟨-, -, -, -, -, rfl⟩ := hs; left; rfl
  | act _ _ hs => obtain ⟨-, -, rfl⟩ := hs; left; rfl
  | setP => left; rfl
  | clrP => left; rfl
  | carn _ hs => rcases hs with rfl | ⟨-, -, rfl⟩ <;> left <;> rfl

/-! ## Target 58: the epoch number -/

/-- Target 58 (trigger). A trigger raises `current_epoch` by exactly 1, starts the new epoch at
    its own slot, and fires only when the old epoch has run `epoch_length_slots` (so two
    triggers are at least that many slots apart: the second needs `start + len ≤ slot`, and
    `start` is the first one's slot). -/
theorem trig_epoch {slot : U64} {a : AC} {payer rkey key : anchor_lang.Pubkey} {s s' : ES}
    (h : TrigStep slot a payer rkey key s s') :
    s'.current_epoch.val = s.current_epoch.val + 1 ∧ s'.epoch_start_slot = slot ∧
    s.epoch_start_slot.val + a.epoch_length_slots.val ≤ slot.val := by
  obtain ⟨⟨-, hd⟩, -, -, -, -, next, seed, pe, hn, -, -, -, rfl⟩ := h
  exact ⟨by simpa using ck32 _ _ _ hn, rfl, hd⟩

/-- Target 58 (every other step). No other step changes `current_epoch`, `epoch_start_slot`
    or `genesis_slot`; so the epoch never falls. -/
theorem epoch_frame {key : anchor_lang.Pubkey} {g g' : G} (h : GStep key g g') :
    g'.es.genesis_slot = g.es.genesis_slot ∧
    ((g'.es.current_epoch = g.es.current_epoch ∧ g'.es.epoch_start_slot = g.es.epoch_start_slot) ∨
     ∃ slot a payer rkey, TrigStep slot a payer rkey key g.es g'.es) := by
  cases h with
  | trig slot a payer rkey _ _ hs =>
    refine ⟨?_, Or.inr ⟨slot, a, payer, rkey, hs⟩⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hs; rfl
  | retry _ _ _ _ _ hs => obtain ⟨-, -, -, -, -, -, rfl⟩ := hs; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | cons _ _ _ _ _ hs =>
    obtain ⟨-, -, -, -, _, -, _, _, -, -, -, -, _, _, _, _, -, -, -, hc⟩ := hs
    rcases hc with ⟨-, -, -, -, -, -, -, -, -, rfl⟩ | ⟨-, rfl⟩ <;>
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | term _ _ hs => obtain ⟨-, -, -, -, -, rfl⟩ := hs; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | act _ _ hs => obtain ⟨-, -, rfl⟩ := hs; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | setP => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | clrP => exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | carn _ hs => rcases hs with rfl | ⟨-, -, rfl⟩ <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem epoch_mono {key : anchor_lang.Pubkey} {g g' : G} (h : GStep key g g') :
    g.es.current_epoch.val ≤ g'.es.current_epoch.val := by
  rcases (epoch_frame h).2 with ⟨he, -⟩ | ⟨_, _, _, _, ht⟩
  · rw [he]
  · have := (trig_epoch ht).1; omega

/-! ## Targets 62 and 63: VRF requests and their windows -/

/-- Target 62 (count). While a generation is pending it has made 1 to 3 requests. -/
theorem attempts_le_three {key : anchor_lang.Pubkey} {g : G} (h : Reach key g)
    (hp : g.es.vrf_pending = true) :
    1 ≤ g.es.vrf_attempts.val ∧ g.es.vrf_attempts.val ≤ 3 :=
  let v := (reach_inv h).vrf hp; ⟨v.1, v.2.1⟩

/-- Target 62 (reveal window). While pending, at every slot up to 300 slots after the latest
    request the terminal reason is `none`: terminal fallback is disabled and consume's
    reason check passes. So every admitted request gets its full 300-slot reveal window
    before the 1,200-slot limit. -/
theorem full_reveal_window {key : anchor_lang.Pubkey} {g : G} (h : Reach key g)
    (hp : g.es.vrf_pending = true) (slot : U64)
    (hs : slot.val ≤ g.es.vrf_request_slot.val + 300) :
    helpers.vrf.terminal_vrf_reason slot g.es.vrf_transition_start_slot g.es.vrf_request_slot
      g.es.vrf_attempts = ok none := by
  obtain ⟨-, -, h3, -, -⟩ := (reach_inv h).vrf hp
  rw [terminal_vrf_reason_eq]
  have e1 : ¬ (1200 ≤ slot.val - g.es.vrf_transition_start_slot.val) := by omega
  have e2 : ¬ (3 ≤ g.es.vrf_attempts.val ∧ 300 < slot.val - g.es.vrf_request_slot.val) := by omega
  simp only [e1, e2, ite_false]

/-- Target 63. Canon 05's retry windows (S = generation start): a retry is admitted only at
    S+301 .. S+899; from the second request on, a public (non-wallet) payer only from
    `request + 601`, and for the first retry that is S+601 .. S+899. -/
theorem retry_windows {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) {slot : U64} {a : AC}
    {payer rkey : anchor_lang.Pubkey} {s' : ES} (hr : RetryStep slot a payer rkey key g.es s') :
    g.es.vrf_transition_start_slot.val + 301 ≤ slot.val ∧
    slot.val ≤ g.es.vrf_transition_start_slot.val + 899 ∧
    (payer ≠ a.wallet_a → payer ≠ a.wallet_b →
      g.es.vrf_request_slot.val + 601 ≤ slot.val ∧
      g.es.vrf_transition_start_slot.val + 601 ≤ slot.val) := by
  obtain ⟨⟨hp, -, h300, hpay, -, -, ⟨-, -, hw⟩, -⟩, -⟩ := hr
  obtain ⟨-, -, -, v4, v5⟩ := (reach_inv h).vrf hp
  have hreq : g.es.vrf_transition_start_slot.val ≤ g.es.vrf_request_slot.val := by
    by_cases h1 : g.es.vrf_attempts.val = 1
    · rw [v4 h1]
    · by_cases h2 : 2 ≤ g.es.vrf_attempts.val
      · have := v5 h2; omega
      · have := ((reach_inv h).vrf hp).1; omega
  refine ⟨by omega, by omega, fun na nb => ?_⟩
  rcases hpay with hpa | hpb | ⟨-, hpub⟩
  · exact absurd hpa na
  · exact absurd hpb nb
  · omega

/-- Target 63. The public can never make the 3rd request: when 2 requests have been made, a
    retry's payer is a keeper wallet. -/
theorem public_never_third {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) {slot : U64}
    {a : AC} {payer rkey : anchor_lang.Pubkey} {s' : ES}
    (hr : RetryStep slot a payer rkey key g.es s') (h2 : g.es.vrf_attempts.val = 2) :
    payer = a.wallet_a ∨ payer = a.wallet_b := by
  obtain ⟨⟨hp, -, -, hpay, -, -, ⟨-, -, hw⟩, -⟩, -⟩ := hr
  obtain ⟨-, -, -, -, v5⟩ := (reach_inv h).vrf hp
  have := v5 (by omega)
  rcases hpay with hpa | hpb | ⟨-, hpub⟩
  · exact Or.inl hpa
  · exact Or.inr hpb
  · omega

/-! ## Target 64: consume vs terminal, and finalisation once per epoch -/

/-- Target 64 (exclusion). At any slot, on any state, consume and terminal fallback cannot
    both succeed: consume needs the terminal reason `none`, terminal needs `some`. -/
theorem consume_term_exclusive {slot ps held : U64} {key : anchor_lang.Pubkey}
    {racct : anchor_lang.AccountInfoData}
    {s s1 s2 : ES} (hc : ConsumeStep slot ps held key racct s s1) (ht : TermStep slot s s2) :
    False := by
  obtain ⟨-, -, h1, -⟩ := hc
  obtain ⟨-, -, -, r, h2, -⟩ := ht
  rw [h1] at h2; simp at h2

/-- Target 64 (once per epoch). Along a run, consume and terminal fallback are the only steps
    that call Staking's finalisation, each passes `current_epoch`, and that epoch number has
    never been finalised before: the list of finalised epochs has no repeats. -/
theorem finalise_fresh {key : anchor_lang.Pubkey} {g : G} (h : Reach key g)
    (hp : g.es.vrf_pending = true) :
    g.es.current_epoch.val ∉ g.fin ∧ g.fin.Nodup := by
  have hI := reach_inv h
  refine ⟨fun hm => ?_, hI.finNd⟩
  rcases hI.fin _ hm with h1 | ⟨-, h2⟩
  · omega
  · rw [hp] at h2; simp at h2

/-! ## Target 65: request binding and fresh seeds -/

/-- Target 65 (binding). Consume accepts only the randomness account the handler stored as
    pending, and the data it acts on is what ORAO's `try_deserialize` parsed from THAT
    account's bytes (`ReadsRequest`: `try_borrow_data` of the passed account, opaque): it is
    V2, carries exactly the seed for `(epoch-state key, genesis, current_epoch, vrf_attempts)`,
    and is fulfilled. -/
theorem consume_bound {slot ps held : U64} {key : anchor_lang.Pubkey}
    {racct : anchor_lang.AccountInfoData} {s s' : ES}
    (h : ConsumeStep slot ps held key racct s s') :
    racct.key = s.pending_randomness_account ∧
    ∃ seed d, helpers.vrf.epoch_vrf_seed key s.genesis_slot s.current_epoch s.vrf_attempts
        = ok seed ∧
      ReadsRequest racct d ∧
      d.version = orao_solana_vrf.epoch_sm.state.RandomnessAccountVersion.V2 ∧
      orao_solana_vrf.epoch_sm.state.RandomnessAccountData.seed d = seed ∧
      (orao_solana_vrf.epoch_sm.state.RandomnessAccountData.randomness d).isSome := by
  obtain ⟨-, -, -, hk, seed, hs, d, rnd, hrd, hv, hsd, hrn, -⟩ := h
  exact ⟨hk, seed, d, hs, hrd, hv, hsd, by simp [hrn]⟩

/-- sha256 collision resistance, as the one property used: different `(epoch, attempt)`
    under the same epoch-state key and genesis slot give different seeds. -/
def SeedInjective : Prop :=
  ∀ (k : anchor_lang.Pubkey) (gs : U64) (e e' : U32) (a a' : U8) (x : Array U8 32#usize),
    helpers.vrf.epoch_vrf_seed k gs e a = ok x → helpers.vrf.epoch_vrf_seed k gs e' a' = ok x →
    e = e' ∧ a = a'

/-- Target 65 (fresh seeds). Along a run, every VRF request (trigger or retry) is for a new
    `(epoch, attempt)` pair, strictly after all earlier ones; and `genesis_slot` and the
    epoch-state key never change. So, under `SeedInjective`, no two requests in a run share a
    seed. -/
theorem requests_fresh {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) : g.reqs.Nodup :=
  (reach_inv h).reqsNd

theorem seeds_distinct (hS : SeedInjective) {k : anchor_lang.Pubkey} {gs : U64} {e e' : U32}
    {a a' : U8} {x y : Array U8 32#usize}
    (hx : helpers.vrf.epoch_vrf_seed k gs e a = ok x)
    (hy : helpers.vrf.epoch_vrf_seed k gs e' a' = ok y)
    (hne : (e.val, a.val) ≠ (e'.val, a'.val)) : x ≠ y := by
  rintro rfl
  obtain ⟨rfl, rfl⟩ := hS k gs e e' a a' x hx hy
  exact hne rfl

/-- The request a trigger or retry makes is the newest: its `(epoch, attempt)` is not in the
    run's history. -/
theorem request_new_trig {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) {slot : U64}
    {a : AC} {payer rkey : anchor_lang.Pubkey} {s' : ES} (ha : ArbReach a)
    (ht : TrigStep slot a payer rkey key g.es s') :
    (s'.current_epoch.val, 1) ∉ g.reqs ∧ s'.current_epoch.val ∉ g.trig.map Prod.fst := by
  have hI := inv_trig (reach_inv h) (arb_reach_inv ha) ht
  refine ⟨(List.nodup_cons.1 hI.reqsNd).1, ?_⟩
  have := hI.trigNd; rw [List.map_cons] at this; exact (List.nodup_cons.1 this).1

theorem request_new_retry {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) {slot : U64}
    {a : AC} {payer rkey : anchor_lang.Pubkey} {s' : ES}
    (hr : RetryStep slot a payer rkey key g.es s') :
    (s'.current_epoch.val, s'.vrf_attempts.val) ∉ g.reqs :=
  (List.nodup_cons.1 (inv_retry (reach_inv h) hr).reqsNd).1

/-! ## Target 72: the trigger bounty -/

/-- Target 72. The bounty is exactly `TRIGGER_BOUNTY_LAMPORTS` = 1,000,000 lamports, paid only
    when the vault holds at least 1,000,000 + its rent-exempt minimum (so it keeps its rent);
    and each trigger opens a new epoch number never opened before in the run, so the bounty is
    paid at most once per epoch number (`request_new_trig`, `bounty_once`). The drain bound
    is `bounty_drain`. -/
theorem bounty_exact {vault payer : anchor_lang.AccountInfoData} (h : TrigBounty vault payer) :
    ∃ rmin need : U64, need.val = 1000000 + rmin.val ∧
      (need.val ≤ vault.lamports.val →
        vault.lamports.val - 1000000 ≥ rmin.val ∧
        ∃ ix, anchor_lang.solana_program.system_instruction.transfer vault.key payer.key
          1000000#u64 = ok ix) := by
  obtain ⟨rent, rmin, need, -, -, hn, hpay⟩ := h
  have hv := (ck_add_some _ _ _ hn).1
  simp at hv
  refine ⟨rmin, need, hv, fun hle => ⟨by omega, ?_⟩⟩
  obtain ⟨ix, -, -, hix, -⟩ := hpay hle
  exact ⟨ix, hix⟩

theorem bounty_once {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) :
    (g.trig.map Prod.fst).Nodup :=
  (reach_inv h).trigNd

/-- Along a run the triggers (newest first, as `(epoch, slot)`) are each at least 150 slots
    after the previous one: every trigger uses the live ArbConfig, whose
    `epoch_length_slots ≥ 150` (target 69), and needs `start + epoch_length ≤ slot` where
    `start` is the previous trigger's slot. -/
theorem trig_spacing {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) :
    g.trig.IsChain (fun a b => b.2 + 150 ≤ a.2) :=
  (reach_inv h).trigChain

theorem chain_span : ∀ (l : List (Nat × Nat)) (a b : Nat × Nat),
    l.IsChain (fun a b => b.2 + 150 ≤ a.2) → l.head? = some a → l.getLast? = some b →
    b.2 + 150 * (l.length - 1) ≤ a.2
  | [], _, _, _, h1, _ => by simp at h1
  | [x], a, b, _, h1, h2 => by simp at h1 h2; subst h1; subst h2; simp
  | x :: y :: l, a, b, hc, h1, h2 => by
    simp at h1; subst h1
    obtain ⟨hxy, hc'⟩ := List.isChain_cons_cons.1 hc
    have ih := chain_span (y :: l) y b hc' rfl (by simpa using h2)
    simp at ih ⊢; omega

/-- Target 72, drain rate. In any run, if the triggers so far span from slot `first` to slot
    `last`, there are at most `(last - first) / 150 + 1` of them; each pays at most
    1,000,000 lamports (`bounty_exact`), so the bounty drains at most
    `1,000,000 × ((last - first) / 150 + 1)` lamports. -/
theorem bounty_drain {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) (a b : Nat × Nat)
    (ha : g.trig.head? = some a) (hb : g.trig.getLast? = some b) :
    150 * (g.trig.length - 1) ≤ a.2 - b.2 ∧
    1000000 * g.trig.length ≤ 1000000 * ((a.2 - b.2) / 150 + 1) := by
  have hs := chain_span g.trig a b (trig_spacing h) ha hb
  have hpos : 0 < g.trig.length := by
    cases hl : g.trig with
    | nil => rw [hl] at ha; simp at ha
    | cons _ _ => simp
  refine ⟨by omega, Nat.mul_le_mul_left _ ?_⟩
  have : g.trig.length - 1 ≤ (a.2 - b.2) / 150 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  omega

/-! ## Target 60, first half: the way back to idle -/

/-- Target 60, VRF half. From any reachable pending state, at every slot at least 1,200 after
    the trigger, terminal fallback's checks pass for anyone (no signer check in TermStep). -/
theorem term_enabled {key : anchor_lang.Pubkey} {g : G} (h : Reach key g)
    (hp : g.es.vrf_pending = true) (slot : U64)
    (hs : g.es.vrf_transition_start_slot.val + 1200 ≤ slot.val) :
    ∃ s', TermStep slot g.es s' ∧ s'.vrf_pending = false ∧ s'.carnage_pending = false := by
  have hI := reach_inv h
  obtain ⟨v1, -⟩ := hI.vrf hp
  refine ⟨_, ⟨hp, by omega, hI.ph2 hp, 2#u8, ?_, rfl⟩, rfl, rfl⟩
  rw [terminal_vrf_reason_eq]
  have : 1200 ≤ slot.val - g.es.vrf_transition_start_slot.val := by omega
  simp [this]

/-- Target 60, Carnage half. A pending Carnage in a reachable state belongs to the current
    epoch and its deadline is at most 1,499 slots after the trigger; so at every slot from
    trigger + 1,500 the Carnage batch's `ExpireOK` (generation = current_epoch = pending
    generation, deadline < slot) holds and `expire_carnage` (permissionless) succeeds. -/
theorem carnage_deadline_bound {key : anchor_lang.Pubkey} {g : G} (h : Reach key g)
    (hc : g.es.carnage_pending = true) (slot : U64)
    (hs : g.es.vrf_transition_start_slot.val + 1500 ≤ slot.val) :
    g.es.carnage_generation = g.es.current_epoch ∧
    g.es.carnage_deadline_slot.val < slot.val := by
  obtain ⟨h1, h2⟩ := (reach_inv h).carn hc
  exact ⟨h1, by omega⟩

/-! ## Bridges: every successful live handler call is a run step -/

/-- The ArbConfig account a trigger reads is the reachable one (Anchor's `seeds` constraint on
    `arb_config`: the single PDA, created by `initialize_arb_config`, changed only by
    `ArbStep`s); this is a hypothesis here. -/
theorem trig_bridge (ctx ctx' : TrigCtx)
    (h : instructions.trigger_epoch_transition.handler ctx = ok (.Ok (), ctx')) (g : G)
    (hg : g.es = ctx.accounts.epoch_state.data) (ha : ArbReach ctx.accounts.arb_config.data) :
    ∃ g', GStep ctx.accounts.epoch_state.info.key g g' ∧ g'.es = ctx'.accounts.epoch_state.data := by
  obtain ⟨c, -, hs, -, -⟩ := trig_ok_inv ctx ctx' h
  rw [← hg] at hs; exact ⟨_, GStep.trig g _ _ _ _ _ ha hs, rfl⟩

theorem retry_bridge (ctx ctx' : RetryCtx)
    (h : instructions.retry_epoch_vrf.handler ctx = ok (.Ok (), ctx')) (g : G)
    (hg : g.es = ctx.accounts.epoch_state.data) :
    ∃ g', GStep ctx.accounts.epoch_state.info.key g g' ∧ g'.es = ctx'.accounts.epoch_state.data := by
  obtain ⟨c, -, hs, -⟩ := retry_ok_inv ctx ctx' h
  rw [← hg] at hs; exact ⟨_, GStep.retry g _ _ _ _ _ hs, rfl⟩

theorem consume_bridge (ctx ctx' : ConsCtx)
    (h : instructions.consume_randomness.handler ctx = ok (.Ok (), ctx')) (g : G)
    (hg : g.es = ctx.accounts.epoch_state.data) :
    ∃ g', GStep ctx.accounts.epoch_state.info.key g g' ∧ g'.es = ctx'.accounts.epoch_state.data := by
  obtain ⟨c, -, hs, -⟩ := consume_ok_inv ctx ctx' h
  rw [← hg] at hs; exact ⟨_, GStep.cons g _ _ _ _ _ hs, rfl⟩

theorem term_bridge (ctx ctx' : TermCtx)
    (h : instructions.terminal_vrf_fallback.handler ctx = ok (.Ok (), ctx')) (g : G)
    (hg : g.es = ctx.accounts.epoch_state.data) (key : anchor_lang.Pubkey) :
    ∃ g', GStep key g g' ∧ g'.es = ctx'.accounts.epoch_state.data := by
  obtain ⟨c, -, hs, -⟩ := term_ok_inv ctx ctx' h
  rw [← hg] at hs; exact ⟨_, GStep.term g _ _ hs, rfl⟩

theorem act_bridge (ctx ctx' : ActCtx)
    (h : instructions.activate_epoch_safety.handler ctx = ok (.Ok (), ctx')) (g : G)
    (hg : g.es = ctx.accounts.epoch_state.data) (key : anchor_lang.Pubkey) :
    ∃ g', GStep key g g' ∧ g'.es = ctx'.accounts.epoch_state.data := by
  obtain ⟨c, -, hs⟩ := act_ok_inv ctx ctx' h
  rw [← hg] at hs; exact ⟨_, GStep.act g _ _ hs, rfl⟩

theorem set_pause_bridge (ctx ctx' : SetPauseCtx)
    (h : instructions.set_trading_pause.handler ctx = ok (.Ok (), ctx')) (g : G)
    (hg : g.es = ctx.accounts.epoch_state.data) (key : anchor_lang.Pubkey) :
    ∃ g', GStep key g g' ∧ g'.es = ctx'.accounts.epoch_state.data := by
  obtain ⟨-, he, -⟩ := set_pause_ok_inv ctx ctx' h
  exact ⟨_, GStep.setP g, by rw [he, hg]⟩

theorem clear_pause_bridge (ctx ctx' : ClearPauseCtx)
    (h : instructions.clear_trading_pause.handler ctx = ok (.Ok (), ctx')) (g : G)
    (hg : g.es = ctx.accounts.epoch_state.data) (key : anchor_lang.Pubkey) :
    ∃ g', GStep key g g' ∧ g'.es = ctx'.accounts.epoch_state.data := by
  obtain ⟨-, he, -⟩ := clear_pause_ok_inv ctx ctx' h
  exact ⟨_, GStep.clrP g, by rw [he, hg]⟩

/-- `initialize_epoch_state` starts a run. -/
theorem init_bridge (ctx ctx' : InitEsCtx)
    (h : instructions.initialize_epoch_state.handler ctx = ok (.Ok (), ctx'))
    (key : anchor_lang.Pubkey) :
    Reach key ⟨ctx'.accounts.epoch_state.data, [], [], []⟩ := by
  obtain ⟨c, -, -, he⟩ := init_es_ok_inv ctx ctx' h
  exact ⟨_, _, _, by rw [he]; exact Relation.ReflTransGen.refl⟩

/-! ## Non-vacuity: a real run -/

/-- A run with a trigger then a terminal fallback exists, as long as the opaque seed hash and
    the ORAO address derivation return (they are total in the live program). It ends idle in
    epoch 1 with one finalisation, one trigger and one request: the run theorems above are
    about non-trivial runs. -/
theorem witness_run (key rkey : anchor_lang.Pubkey) (s : ES) (bump : U8) (a : AC) (ha : ArbReach a)
    (hlen : a.epoch_length_slots.val = 150) (hps : a.pause_slots.val = 0)
    (seed : Array U8 32#usize)
    (hseed : helpers.vrf.epoch_vrf_seed key 0#u64 1#u32 1#u8 = ok seed)
    (haddr : ReqAddr seed rkey) :
    ∃ g, Reach key g ∧ g.es.current_epoch.val = 1 ∧ g.es.vrf_pending = false ∧
      g.es.carnage_pending = false ∧ g.fin = [1] ∧ g.trig = [(1, 150)] ∧ g.reqs = [(1, 1)] := by
  obtain ⟨next, hn⟩ : ∃ next, U32.checked_add 0#u32 1#u32 = some next := by
    have := U32.checked_add_bv_spec 0#u32 1#u32
    cases h : U32.checked_add 0#u32 1#u32 with
    | none => rw [h] at this; simp [U32.max, U32.numBits] at this
    | some z => exact ⟨z, rfl⟩
  have hnv : next.val = 1 := by simpa using ck32 _ _ _ hn
  have hnext : next = 1#u32 := by apply UScalar.eq_of_val_eq; simp [hnv]
  subst hnext
  obtain ⟨pe, hpe, -⟩ := ck_add_of_le 150#u64 a.pause_slots (by simp [hps, U64.max, U64.numBits])
  let s0 := initES s 0#u64 bump
  let s1 : ES := { s0 with
      current_epoch := 1#u32, epoch_start_slot := 150#u64, pause_end_slot := pe,
      vrf_request_slot := 150#u64, vrf_transition_start_slot := 150#u64,
      pending_seed_slot := 150#u64, vrf_attempts := 1#u8, vrf_pending := true,
      taxes_confirmed := false, pending_randomness_account := rkey }
  have ht : TrigStep 150#u64 a a.wallet_a rkey key s0 s1 :=
    ⟨by simp [s0, initES, hlen, U64.max, U64.numBits], Or.inl rfl, rfl, rfl, rfl, 1#u32, seed, pe, hn, hseed, haddr,
      hpe, rfl⟩
  have hterm : TermStep 1350#u64 s1 _ :=
    ⟨rfl, by simp [s1], by simp [s1, s0, initES], 2#u8,
      by rw [terminal_vrf_reason_eq]; simp [s1], rfl⟩
  refine ⟨_, ⟨s, 0#u64, bump, Relation.ReflTransGen.tail
    (Relation.ReflTransGen.tail Relation.ReflTransGen.refl (GStep.trig _ _ _ _ _ _ ha ht))
    (GStep.term _ _ _ hterm)⟩, ?_⟩
  simp [s1, g0]

/-! ## Target 67 (epoch side) along a run -/

/-- Target 67, epoch side. A consume never moves the pause end earlier, and the new end is at
    least `slot + pause_slots`. -/
theorem consume_keeps_pause {slot ps held : U64} {key : anchor_lang.Pubkey}
    {racct : anchor_lang.AccountInfoData} {s s' : ES}
    (h : ConsumeStep slot ps held key racct s s') :
    s.pause_end_slot.val ≤ s'.pause_end_slot.val ∧ slot.val + ps.val ≤ s'.pause_end_slot.val := by
  obtain ⟨-, -, -, -, _, -, _, _, -, -, -, -, _, _, _, pe, -, -, hpe, hc⟩ := h
  have := consume_pause_end_never_shortens _ _ _ _ hpe
  rcases hc with ⟨-, -, -, -, -, -, -, -, -, rfl⟩ | ⟨-, rfl⟩ <;> exact this

/-- The key whose 32 bytes are all `k` (`keyOf 0` is the zero key). -/
def keyOf (k : U8) : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 k) (by simp)

theorem keyOf_ne {a b : U8} (h : a ≠ b) : keyOf a ≠ keyOf b := by
  intro he
  have := congrArg (fun x : anchor_lang.Pubkey => x.val) he
  simp [keyOf, Array.make] at this
  exact h this

theorem zeroKey_eq : zeroKey = keyOf 0#u8 := rfl

/-- Non-vacuity of `ArbReach`: with any context whose payer is key 1 and a clock that returns,
    `initialize_arb_config` (keeper wallets 2 and 3, pause authority 4, tripwire 5, pause 0,
    epoch length 150) succeeds and gives a reachable ArbConfig with those numbers. -/
theorem arb_witness (ctx : InitArbCtx) (cl : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok cl)) (hp : ctx.accounts.payer.info.key = keyOf 1#u8) :
    ∃ a : AC, ArbReach a ∧ a.epoch_length_slots.val = 150 ∧ a.pause_slots.val = 0 := by
  have k : ∀ i j : U8, i.val ≠ j.val → keyOf i ≠ keyOf j :=
    fun i j h => keyOf_ne (fun e => h (congrArg UScalar.val e))
  have hb : BoundsOK 0#u64 150#u64 := by simp [BoundsOK]
  have hr : RolesDistinct (keyOf 1#u8) (keyOf 2#u8) (keyOf 3#u8) (keyOf 4#u8) (keyOf 5#u8) :=
    ⟨k _ _ (by simp), k _ _ (by simp), k _ _ (by simp), k _ _ (by simp), k _ _ (by simp),
     k _ _ (by simp), k _ _ (by simp), k _ _ (by simp), k _ _ (by simp)⟩
  have z2 : keyOf 2#u8 ≠ zeroKey := by rw [zeroKey_eq]; exact k _ _ (by simp)
  have z3 : keyOf 3#u8 ≠ zeroKey := by rw [zeroKey_eq]; exact k _ _ (by simp)
  have z4 : keyOf 4#u8 ≠ zeroKey := by rw [zeroKey_eq]; exact k _ _ (by simp)
  have z5 : keyOf 5#u8 ≠ zeroKey := by rw [zeroKey_eq]; exact k _ _ (by simp)
  have z1 : keyOf 1#u8 ≠ zeroKey := by rw [zeroKey_eq]; exact k _ _ (by simp)
  have hok : ∃ ctx', instructions.initialize_arb_config.handler ctx (keyOf 2#u8) (keyOf 3#u8)
      0#u64 150#u64 (keyOf 4#u8) (keyOf 5#u8) = ok (.Ok (), ctx') := by
    unfold instructions.initialize_arb_config.handler
    simp [bounds_spec, no_zero_make_spec, role_overlap_spec, bind_ok, lift, es_signer_key,
      es_deref_mut, es_default_key, hb, hr, hp, z2, z3, z4, z5, hclk]
  obtain ⟨ctx', hh⟩ := hok
  obtain ⟨-, -, -, -, -, -, he⟩ := init_arb_ok_inv ctx ctx' _ _ _ _ _ _ hh
  exact ⟨_, ⟨ctx, ctx', _, _, _, _, _, _, by rw [hp]; exact z1, hh, Relation.ReflTransGen.refl⟩,
    by rw [he]; rfl, by rw [he]; rfl⟩
/-- Non-vacuity of the whole run model, with the ArbConfig made by a real
    `initialize_arb_config` call: genesis, then a trigger (using that ArbConfig), then a
    terminal fallback. Assumes only that the clock, the seed hash and the ORAO address calls
    return. -/
theorem witness_run_full (ctx : InitArbCtx) (cl : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok cl)) (hp : ctx.accounts.payer.info.key = keyOf 1#u8)
    (key rkey : anchor_lang.Pubkey) (s : ES) (bump : U8) (seed : Array U8 32#usize)
    (hseed : helpers.vrf.epoch_vrf_seed key 0#u64 1#u32 1#u8 = ok seed)
    (haddr : ReqAddr seed rkey) :
    ∃ g, Reach key g ∧ g.es.current_epoch.val = 1 ∧ g.es.vrf_pending = false ∧
      g.es.carnage_pending = false ∧ g.fin = [1] ∧ g.trig = [(1, 150)] ∧ g.reqs = [(1, 1)] := by
  obtain ⟨a, ha, hlen, hps⟩ := arb_witness ctx cl hclk hp
  exact witness_run key rkey s bump a ha hlen hps seed hseed haddr

end FffProofs.EpochSm
