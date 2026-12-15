/- The epoch state machine, step by step, on the LIVE handlers (programs/epoch-program/src/
   instructions/*.rs, 09fa2c6fc, byte-identical copies in rust/fff_epoch_sm, pinned).

   For each handler we define its effect as a relation `XStep slot … s s'` on `EpochState` and
   prove: if the live handler returns `Ok`, then the clock read returned some `c` and
   `XStep c.slot … s s'` holds. `Clock::get` is `opaque`: the proofs use nothing about its value,
   so they hold for any slot, and the trace theorems (EpochTrace.lean) may use a different slot
   at every step (the clock is an explicit per-step parameter). Other opaque calls (ORAO, the
   staking CPI, the seed hash, rent, the system transfer) appear as equations the step records.

   Anchor's account constraints (seeds, `initialized`, signer) run before a handler and are not
   in the model. On `Err`, Solana discards every write. -/
import FffProofs.EpochArb
open Aeneas Aeneas.Std Result fff_epoch_sm

namespace FffProofs.EpochSm

@[simp] theorem ca_none_to_u8 :
    fff_epoch_sm.state.enums.CarnageActionSm.to_u8 .None = ok 0#u8 := by
  simp [fff_epoch_sm.state.enums.CarnageActionSm.to_u8]; rfl

@[simp] theorem tok_to_u8_crime :
    fff_epoch_sm.state.enums.TokenSm.to_u8 .Crime = ok 0#u8 := by
  simp [fff_epoch_sm.state.enums.TokenSm.to_u8]; rfl

@[simp] theorem tok_to_u8_fraud :
    fff_epoch_sm.state.enums.TokenSm.to_u8 .Fraud = ok 1#u8 := by
  simp [fff_epoch_sm.state.enums.TokenSm.to_u8]; rfl

/-! ## initialize_epoch_state -/

/-- The state `initialize_epoch_state` writes (initialize_epoch_state.rs:34-81). -/
def initES (s : ES) (slot : U64) (bump : U8) : ES :=
  { s with
    genesis_slot := slot, current_epoch := 0#u32, epoch_start_slot := slot, cheap_side := 0#u8,
    low_tax_bps := 300#u16, high_tax_bps := 1400#u16,
    crime_buy_tax_bps := 300#u16, crime_sell_tax_bps := 1400#u16,
    fraud_buy_tax_bps := 1400#u16, fraud_sell_tax_bps := 300#u16,
    vrf_request_slot := 0#u64, vrf_pending := false, taxes_confirmed := true,
    pending_randomness_account := zeroKey, carnage_pending := false, carnage_target := 0#u8,
    carnage_action := 0#u8, carnage_deadline_slot := 0#u64, carnage_lock_slot := 0#u64,
    last_carnage_epoch := 0#u32, pause_end_slot := 0#u64, trading_paused := false,
    safety_version := 1#u8, vrf_transition_start_slot := 0#u64, pending_seed_slot := 0#u64,
    vrf_attempts := 0#u8, carnage_generation := 0#u32, last_degraded_epoch := 0#u32,
    last_vrf_fallback_reason := 0#u8, reserved := Array.repeat 28#usize 0#u8,
    initialized := true, bump := bump }

abbrev InitEsCtx := anchor_lang.Context instructions.initialize_epoch_state.InitializeEpochState
  instructions.initialize_epoch_state.InitializeEpochStateBumps

theorem init_es_ok_inv (ctx ctx' : InitEsCtx)
    (h : instructions.initialize_epoch_state.handler ctx = ok (.Ok (), ctx')) :
    ∃ c : anchor_lang.Clock, anchor_lang.Clock.get = ok (.Ok c) ∧
      ctx.accounts.epoch_state.data.initialized = false ∧
      ctx'.accounts.epoch_state.data =
        initES ctx.accounts.epoch_state.data c.slot ctx.bumps.epoch_state := by
  unfold instructions.initialize_epoch_state.handler at h
  cases hc : anchor_lang.Clock.get with
  | vis i k => simp [hc] at h
  | div => simp [hc] at h
  | ret rc =>
  cases rc with
  | Err e => simp [hc] at h
  | Ok c =>
  refine ⟨c, rfl, ?_⟩
  by_cases hi : ctx.accounts.epoch_state.data.initialized = true <;>
    simp [hc, hi, constants.GENESIS_LOW_TAX_BPS, constants.GENESIS_HIGH_TAX_BPS,
      constants.EPOCH_SAFETY_VERSION] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨by simpa using hi, rfl⟩

/-! ## activate_epoch_safety -/

def ActStep (slot : U64) (s s' : ES) : Prop :=
  s.safety_version = 0#u8 ∧ s.carnage_pending = false ∧
  s' = { s with
    vrf_transition_start_slot := if s.vrf_pending then slot else 0#u64,
    vrf_attempts := if s.vrf_pending then 3#u8 else 0#u8,
    pending_seed_slot := 0#u64, carnage_generation := 0#u32, last_degraded_epoch := 0#u32,
    last_vrf_fallback_reason := 0#u8, reserved := Array.repeat 28#usize 0#u8,
    safety_version := 1#u8 }

abbrev ActCtx := anchor_lang.Context instructions.activate_epoch_safety.ActivateEpochSafety
  instructions.activate_epoch_safety.ActivateEpochSafetyBumps

theorem act_ok_inv (ctx ctx' : ActCtx)
    (h : instructions.activate_epoch_safety.handler ctx = ok (.Ok (), ctx')) :
    ∃ c : anchor_lang.Clock, anchor_lang.Clock.get = ok (.Ok c) ∧
      ActStep c.slot ctx.accounts.epoch_state.data ctx'.accounts.epoch_state.data := by
  unfold instructions.activate_epoch_safety.handler at h
  cases hc : anchor_lang.Clock.get with
  | vis i k => simp [hc] at h; split_ifs at h <;> simp at h
  | div => simp [hc] at h; split_ifs at h <;> simp at h
  | ret rc =>
  cases rc with
  | Err e =>
    by_cases h0 : ctx.accounts.epoch_state.data.safety_version = 0#u8 <;>
    by_cases h1 : ctx.accounts.epoch_state.data.carnage_pending = true <;> simp [hc, h0, h1] at h
  | Ok c =>
  refine ⟨c, rfl, ?_⟩
  by_cases h0 : ctx.accounts.epoch_state.data.safety_version = 0#u8 <;>
  by_cases h1 : ctx.accounts.epoch_state.data.carnage_pending = true <;>
  by_cases h2 : ctx.accounts.epoch_state.data.vrf_pending = true <;>
    simp [hc, h0, h1, h2, constants.MAX_VRF_ATTEMPTS, constants.EPOCH_SAFETY_VERSION] at h <;>
    (obtain ⟨-, rfl⟩ := h; simp [ActStep, h0, h1, h2])

/-! ## terminal_vrf_fallback -/

/-- Staking finalisation as the live code calls it (opaque CPI, gap E32). -/
abbrev Fin (sa sp prog : anchor_lang.AccountInfoData) (bump : U8) (epoch : U32) : Prop :=
  helpers.staking.finalize_staking_epoch sa sp prog bump epoch = ok (.Ok ())

def TermStep (slot : U64) (s s' : ES) : Prop :=
  s.vrf_pending = true ∧ 0 < s.vrf_attempts.val ∧ s.carnage_pending = false ∧
  ∃ r : U8, helpers.vrf.terminal_vrf_reason slot s.vrf_transition_start_slot s.vrf_request_slot
      s.vrf_attempts = ok (some r) ∧
  s' = { s with
    vrf_pending := false, taxes_confirmed := true, vrf_request_slot := 0#u64,
    pending_randomness_account := zeroKey, pending_seed_slot := 0#u64,
    last_degraded_epoch := s.current_epoch, last_vrf_fallback_reason := r,
    carnage_pending := false, carnage_generation := 0#u32, carnage_action := 0#u8,
    carnage_deadline_slot := 0#u64, carnage_lock_slot := 0#u64 }

abbrev TermCtx := anchor_lang.Context instructions.terminal_vrf_fallback.TerminalVrfFallback
  instructions.terminal_vrf_fallback.TerminalVrfFallbackBumps

theorem term_ok_inv (ctx ctx' : TermCtx)
    (h : instructions.terminal_vrf_fallback.handler ctx = ok (.Ok (), ctx')) :
    ∃ c : anchor_lang.Clock, anchor_lang.Clock.get = ok (.Ok c) ∧
      TermStep c.slot ctx.accounts.epoch_state.data ctx'.accounts.epoch_state.data ∧
      Fin ctx.accounts.staking_authority ctx.accounts.stake_pool ctx.accounts.staking_program
        ctx.bumps.staking_authority ctx.accounts.epoch_state.data.current_epoch := by
  unfold instructions.terminal_vrf_fallback.handler at h
  cases hc : anchor_lang.Clock.get with
  | vis i k => simp [hc] at h
  | div => simp [hc] at h
  | ret rc =>
  cases rc with
  | Err e => simp [hc] at h
  | Ok c =>
  refine ⟨c, rfl, ?_⟩
  simp only [hc, bind_ok, es_res_branch_ok, es_deref] at h
  split_ifs at h with h0 h1 h2 <;> simp at h
  rw [terminal_vrf_reason_eq] at h
  set s := ctx.accounts.epoch_state.data
  generalize hr : (if 1200 ≤ c.slot.val - s.vrf_transition_start_slot.val then some 2#u8
      else if 3 ≤ s.vrf_attempts.val ∧ 300 < c.slot.val - s.vrf_request_slot.val then some 1#u8
      else none) = o at h
  cases o with
  | none => simp [core.option.Option.ok_or] at h
  | some r =>
  simp only [core.option.Option.ok_or, bind_ok, es_res_branch_ok] at h
  cases hf : helpers.staking.finalize_staking_epoch ctx.accounts.staking_authority
      ctx.accounts.stake_pool ctx.accounts.staking_program ctx.bumps.staking_authority
      s.current_epoch with
  | vis i k => simp [hf] at h
  | div => simp [hf] at h
  | ret rf =>
  cases rf with
  | Err e => simp [hf] at h
  | Ok u =>
  simp [hf] at h
  obtain ⟨-, rfl⟩ := h
  refine ⟨⟨by simpa using h0, by simpa [UScalar.lt_equiv] using h1, by simpa using h2, r,
    by rw [terminal_vrf_reason_eq, hr], rfl⟩, hf⟩

/-! ## retry_epoch_vrf -/

/-- The checks `retry_epoch_vrf` makes before requesting (retry_epoch_vrf.rs:130-183), as
    numbers: the 300-slot timeout has passed, the payer is a keeper wallet or the public window
    is open, fewer than 3 requests so far, the generation is under 1200 slots old, the new
    request keeps its full 300-slot reveal window, and the account is a new one. -/
def RetryGuard (slot : U64) (a : AC) (payer rkey : anchor_lang.Pubkey) (s : ES) : Prop :=
  s.vrf_pending = true ∧ 0 < s.vrf_attempts.val ∧
  300 < slot.val - s.vrf_request_slot.val ∧
  (payer = a.wallet_a ∨ payer = a.wallet_b ∨
    (s.vrf_request_slot.val + 600 ≤ U64.max ∧ s.vrf_request_slot.val + 600 < slot.val)) ∧
  s.vrf_attempts.val < 3 ∧ slot.val - s.vrf_transition_start_slot.val < 1200 ∧
  (slot.val + 300 ≤ U64.max ∧ s.vrf_transition_start_slot.val + 1200 ≤ U64.max ∧
    slot.val + 300 < s.vrf_transition_start_slot.val + 1200) ∧
  rkey ≠ s.pending_randomness_account

/-- The ORAO request PDA for a seed, as the live code derives it (gaps E30 and the constant). -/
def ReqAddr (seed : Array U8 32#usize) (addr : anchor_lang.Pubkey) : Prop :=
  ∃ oid, constants.ORAO_VRF_PROGRAM_ID = ok oid ∧
    orao_solana_vrf.epoch_sm.randomness_account_address oid seed = ok addr

def RetryStep (slot : U64) (a : AC) (payer rkey key : anchor_lang.Pubkey) (s s' : ES) : Prop :=
  RetryGuard slot a payer rkey s ∧
  ∃ next seed, U8.checked_add s.vrf_attempts 1#u8 = some next ∧
    helpers.vrf.epoch_vrf_seed key s.genesis_slot s.current_epoch next = ok seed ∧
    ReqAddr seed rkey ∧
    s' = { s with vrf_request_slot := slot, pending_randomness_account := rkey,
                  pending_seed_slot := slot, vrf_attempts := next }

abbrev RetryCtx := anchor_lang.Context instructions.retry_epoch_vrf.RetryEpochVrf
  instructions.retry_epoch_vrf.RetryEpochVrfBumps

theorem retry_ok_inv (ctx ctx' : RetryCtx)
    (h : instructions.retry_epoch_vrf.handler ctx = ok (.Ok (), ctx')) :
    ∃ c : anchor_lang.Clock, anchor_lang.Clock.get = ok (.Ok c) ∧
      RetryStep c.slot ctx.accounts.arb_config.data ctx.accounts.payer.info.key
        ctx.accounts.randomness_account.key ctx.accounts.epoch_state.info.key
        ctx.accounts.epoch_state.data ctx'.accounts.epoch_state.data ∧
      ctx'.accounts.arb_config.data = ctx.accounts.arb_config.data := by
  unfold instructions.retry_epoch_vrf.handler at h
  cases hc : anchor_lang.Clock.get with
  | vis i k => simp [hc] at h
  | div => simp [hc] at h
  | ret rc =>
  cases rc with
  | Err e => simp [hc] at h
  | Ok c =>
  refine ⟨c, rfl, ?_⟩
  simp only [hc, bind_ok, es_res_branch_ok, es_deref, lift, es_signer_key, es_key_eq,
    retry_preserves_full_reveal_window_eq, is_public_retry_open_eq,
    anchor_lang.AccountInfoData.impl.key, es_account_key, constants.VRF_TIMEOUT_SLOTS,
    constants.MAX_VRF_ATTEMPTS, constants.MAX_VRF_PENDING_SLOTS] at h
  have e1 := sat_sub_val c.slot ctx.accounts.epoch_state.data.vrf_request_slot
  have e2 := sat_sub_val c.slot ctx.accounts.epoch_state.data.vrf_transition_start_slot
  generalize core.num.U64.saturating_sub c.slot ctx.accounts.epoch_state.data.vrf_request_slot
    = x1 at h e1
  generalize core.num.U64.saturating_sub c.slot
    ctx.accounts.epoch_state.data.vrf_transition_start_slot = x2 at h e2
  by_cases g1 : ctx.accounts.epoch_state.data.vrf_pending = true
  swap; · simp [g1] at h
  by_cases g2 : ctx.accounts.epoch_state.data.vrf_attempts > 0#u8
  swap; · simp [g1, g2] at h
  by_cases g3 : x1 > 300#u64
  swap; · simp [g1, g2, g3] at h
  by_cases g5 : ctx.accounts.epoch_state.data.vrf_attempts < 3#u8
  swap; · simp only [g1, g2, g3, g5, ite_true, ite_false] at h; split_ifs at h <;> simp at h
  by_cases g6 : x2 < 1200#u64
  swap; · simp only [g1, g2, g3, g5, g6, ite_true, ite_false] at h; split_ifs at h <;> simp at h
  simp only [g1, g2, g3, g5, g6, ite_true] at h
  split_ifs at h <;> (try simp at h)
  · rename_i pa w rk
    cases hn : U8.checked_add ctx.accounts.epoch_state.data.vrf_attempts 1#u8 with
    | none => simp [hn, core.option.Option.ok_or] at h
    | some next =>
    simp only [hn, core.option.Option.ok_or, bind_ok, es_res_branch_ok] at h
    cases hs : helpers.vrf.epoch_vrf_seed ctx.accounts.epoch_state.info.key
        ctx.accounts.epoch_state.data.genesis_slot ctx.accounts.epoch_state.data.current_epoch
        next with
    | vis i k => simp [hs] at h
    | div => simp [hs] at h
    | ret seed =>
    cases ho : constants.ORAO_VRF_PROGRAM_ID with
    | vis i k => simp [hs, ho] at h
    | div => simp [hs, ho] at h
    | ret oid =>
    cases hra : orao_solana_vrf.epoch_sm.randomness_account_address oid seed with
    | vis i k => simp [hs, ho, hra] at h
    | div => simp [hs, ho, hra] at h
    | ret exp =>
    by_cases hk : ctx.accounts.randomness_account.key = exp
    swap
    · simp [hs, ho, hra, hk, core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default] at h
    simp only [hs, ho, hra, hk, bind_ok, bind_tc_ok, decide_not, not_true_eq_false, decide_false, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, es_key_eq, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false, anchor_lang.Program.to_account_info, anchor_lang.SignerData.to_account_info,
      anchor_lang.Account.to_account_info, anchor_lang.AccountInfoData.to_account_info] at h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨cc, -, h⟩ := h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨r2, -, h⟩ := h
    cases r2 with
    | Err e => simp at h
    | Ok u =>
    simp at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨⟨⟨g1, ?_, ?_, Or.inl (by simpa using pa), ?_, ?_, by simp at w ⊢; omega, by simpa using rk⟩, next, seed, hn, hs, ⟨oid, ho, hk ▸ hra⟩, ?_⟩, rfl⟩
    · simpa [UScalar.lt_equiv] using g2
    · simp only [GT.gt, UScalar.lt_equiv] at g3; simp at g3; omega
    · simpa [UScalar.lt_equiv] using g5
    · simp only [UScalar.lt_equiv] at g6; simp at g6; omega
    · rw [hk]
  · rename_i _ pb w rk
    cases hn : U8.checked_add ctx.accounts.epoch_state.data.vrf_attempts 1#u8 with
    | none => simp [hn, core.option.Option.ok_or] at h
    | some next =>
    simp only [hn, core.option.Option.ok_or, bind_ok, es_res_branch_ok] at h
    cases hs : helpers.vrf.epoch_vrf_seed ctx.accounts.epoch_state.info.key
        ctx.accounts.epoch_state.data.genesis_slot ctx.accounts.epoch_state.data.current_epoch
        next with
    | vis i k => simp [hs] at h
    | div => simp [hs] at h
    | ret seed =>
    cases ho : constants.ORAO_VRF_PROGRAM_ID with
    | vis i k => simp [hs, ho] at h
    | div => simp [hs, ho] at h
    | ret oid =>
    cases hra : orao_solana_vrf.epoch_sm.randomness_account_address oid seed with
    | vis i k => simp [hs, ho, hra] at h
    | div => simp [hs, ho, hra] at h
    | ret exp =>
    by_cases hk : ctx.accounts.randomness_account.key = exp
    swap
    · simp [hs, ho, hra, hk, core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default] at h
    simp only [hs, ho, hra, hk, bind_ok, bind_tc_ok, decide_not, not_true_eq_false, decide_false, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, es_key_eq, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false, anchor_lang.Program.to_account_info, anchor_lang.SignerData.to_account_info,
      anchor_lang.Account.to_account_info, anchor_lang.AccountInfoData.to_account_info] at h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨cc, -, h⟩ := h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨r2, -, h⟩ := h
    cases r2 with
    | Err e => simp at h
    | Ok u =>
    simp at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨⟨⟨g1, ?_, ?_, Or.inr (Or.inl (by simpa using pb)), ?_, ?_, by simp at w ⊢; omega, by simpa using rk⟩, next, seed, hn, hs, ⟨oid, ho, hk ▸ hra⟩, ?_⟩, rfl⟩
    · simpa [UScalar.lt_equiv] using g2
    · simp only [GT.gt, UScalar.lt_equiv] at g3; simp at g3; omega
    · simpa [UScalar.lt_equiv] using g5
    · simp only [UScalar.lt_equiv] at g6; simp at g6; omega
    · rw [hk]
  · rename_i _ _ pw w rk
    cases hn : U8.checked_add ctx.accounts.epoch_state.data.vrf_attempts 1#u8 with
    | none => simp [hn, core.option.Option.ok_or] at h
    | some next =>
    simp only [hn, core.option.Option.ok_or, bind_ok, es_res_branch_ok] at h
    cases hs : helpers.vrf.epoch_vrf_seed ctx.accounts.epoch_state.info.key
        ctx.accounts.epoch_state.data.genesis_slot ctx.accounts.epoch_state.data.current_epoch
        next with
    | vis i k => simp [hs] at h
    | div => simp [hs] at h
    | ret seed =>
    cases ho : constants.ORAO_VRF_PROGRAM_ID with
    | vis i k => simp [hs, ho] at h
    | div => simp [hs, ho] at h
    | ret oid =>
    cases hra : orao_solana_vrf.epoch_sm.randomness_account_address oid seed with
    | vis i k => simp [hs, ho, hra] at h
    | div => simp [hs, ho, hra] at h
    | ret exp =>
    by_cases hk : ctx.accounts.randomness_account.key = exp
    swap
    · simp [hs, ho, hra, hk, core.cmp.PartialEq.ne.trait_default,
        core.cmp.PartialEq.ne.default] at h
    simp only [hs, ho, hra, hk, bind_ok, bind_tc_ok, decide_not, not_true_eq_false, decide_false, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, es_key_eq, decide_true, Bool.not_true, Bool.false_eq_true,
      ite_false, anchor_lang.Program.to_account_info, anchor_lang.SignerData.to_account_info,
      anchor_lang.Account.to_account_info, anchor_lang.AccountInfoData.to_account_info] at h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨cc, -, h⟩ := h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨r2, -, h⟩ := h
    cases r2 with
    | Err e => simp at h
    | Ok u =>
    simp at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨⟨⟨g1, ?_, ?_, Or.inr (Or.inr (by simpa using pw)), ?_, ?_, by simp at w ⊢; omega, by simpa using rk⟩, next, seed, hn, hs, ⟨oid, ho, hk ▸ hra⟩, ?_⟩, rfl⟩
    · simpa [UScalar.lt_equiv] using g2
    · simp only [GT.gt, UScalar.lt_equiv] at g3; simp at g3; omega
    · simpa [UScalar.lt_equiv] using g5
    · simp only [UScalar.lt_equiv] at g6; simp at g6; omega
    · rw [hk]

/-! ## consume_randomness -/

abbrev ConsCtx := anchor_lang.Context instructions.consume_randomness.ConsumeRandomness
  instructions.consume_randomness.ConsumeRandomnessBumps

theorem zip_all_eq {α : Type} : ∀ (l1 l2 : List α), l1.length = l2.length →
    (∀ p ∈ List.zip l1 l2, p.1 = p.2) → l1 = l2
  | [], [], _, _ => rfl
  | a :: l1, b :: l2, hl, h => by
    have := h (a, b) (by simp)
    simp at this; subst this
    rw [zip_all_eq l1 l2 (by simpa using hl) (fun p hp => h p (by simp [hp]))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem allM_true {α : Type} (f : α → Result Bool) : ∀ (l : List α),
    List.allM f l = ok true → ∀ x ∈ l, f x = ok true
  | [], _ => by simp
  | a :: l, h => by
    intro x hx
    simp only [List.allM_cons] at h
    cases hfa : f a with
    | vis i k => simp [hfa] at h
    | div => simp [hfa] at h
    | ret b =>
      cases b with
      | false => simp [hfa, pure] at h
      | true =>
        simp [hfa] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact allM_true f l h x hx

theorem arr_eq_of_true {N : Usize} (a b : Array U8 N)
    (h : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok true) : a = b := by
  unfold core.array.equality.PartialEqArray.eq at h
  have hl : a.length = b.length := by simp [Array.length]
  simp only [hl, ite_true] at h
  have hall := allM_true _ _ h
  apply Aeneas.Std.Array.ext
  apply zip_all_eq _ _ (by simp)
  intro p hp
  have := hall p hp
  simp [liftFun2] at this
  exact UScalar.eq_of_val_eq this


def tokU8 : fff_epoch_sm.state.enums.TokenSm → U8
  | .Crime => 0#u8 | .Fraud => 1#u8

def caU8 : fff_epoch_sm.state.enums.CarnageActionSm → U8
  | .None => 0#u8 | .Burn => 1#u8 | .Sell => 2#u8

@[simp] theorem tok_to_u8_eq (t : fff_epoch_sm.state.enums.TokenSm) :
    fff_epoch_sm.state.enums.TokenSm.to_u8 t = ok (tokU8 t) := by
  cases t <;> simp [tokU8]

@[simp] theorem ca_to_u8_eq (t : fff_epoch_sm.state.enums.CarnageActionSm) :
    fff_epoch_sm.state.enums.CarnageActionSm.to_u8 t = ok (caU8 t) := by
  cases t <;> simp [caU8, fff_epoch_sm.state.enums.CarnageActionSm.to_u8] <;> rfl

abbrev TaxCfg := helpers.tax_derivation.TaxConfig

def lowRateOf (tc : TaxCfg) : U16 :=
  core.cmp.impls.OrdU16.min (core.cmp.impls.OrdU16.min (core.cmp.impls.OrdU16.min
    tc.crime_buy_tax_bps tc.crime_sell_tax_bps) tc.fraud_buy_tax_bps) tc.fraud_sell_tax_bps

def highRateOf (tc : TaxCfg) : U16 :=
  core.cmp.impls.OrdU16.max (core.cmp.impls.OrdU16.max (core.cmp.impls.OrdU16.max
    tc.crime_buy_tax_bps tc.crime_sell_tax_bps) tc.fraud_buy_tax_bps) tc.fraud_sell_tax_bps

/-- What `consume_randomness` writes before its carnage branch (consume_randomness.rs). -/
def consumeBase (s : ES) (tc : TaxCfg) (pe : U64) : ES :=
  { s with
    cheap_side := tokU8 tc.cheap_side,
    crime_buy_tax_bps := tc.crime_buy_tax_bps, crime_sell_tax_bps := tc.crime_sell_tax_bps,
    fraud_buy_tax_bps := tc.fraud_buy_tax_bps, fraud_sell_tax_bps := tc.fraud_sell_tax_bps,
    low_tax_bps := lowRateOf tc, high_tax_bps := highRateOf tc,
    pause_end_slot := pe, vrf_pending := false, taxes_confirmed := true,
    vrf_request_slot := 0#u64, pending_randomness_account := zeroKey, pending_seed_slot := 0#u64 }

/-- `d` is what the live handler parsed from the randomness account `racct`: the bytes
    `try_borrow_data` returned for that account (opaque, gap E12), taken whole, and run through
    ORAO's `try_deserialize` (opaque, gap E26). Nothing is assumed about either function. -/
def ReadsRequest (racct : anchor_lang.AccountInfoData)
    (d : orao_solana_vrf.epoch_sm.state.RandomnessAccountData) : Prop :=
  ∃ db sl rest, anchor_lang.AccountInfoData.try_borrow_data racct = ok db ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) db.r () = ok sl ∧
    orao_solana_vrf.epoch_sm.state.RandomnessAccountData.try_deserialize sl = ok (.Ok d, rest)

def ConsumeStep (slot pauseSlots held : U64) (key : anchor_lang.Pubkey)
    (racct : anchor_lang.AccountInfoData) (s s' : ES) : Prop :=
  s.vrf_pending = true ∧ 0 < s.vrf_attempts.val ∧
  helpers.vrf.terminal_vrf_reason slot s.vrf_transition_start_slot s.vrf_request_slot
      s.vrf_attempts = ok none ∧
  racct.key = s.pending_randomness_account ∧
  ∃ seed, helpers.vrf.epoch_vrf_seed key s.genesis_slot s.current_epoch s.vrf_attempts = ok seed ∧
  ∃ (d : orao_solana_vrf.epoch_sm.state.RandomnessAccountData) (rnd : Array U8 64#usize),
    ReadsRequest racct d ∧ d.version = .V2 ∧ d.seed = seed ∧ d.randomness = some rnd ∧
  ∃ (v : Array U8 32#usize) (tok : fff_epoch_sm.state.enums.TokenSm) (tc : TaxCfg) (pe : U64),
    fff_epoch_sm.state.enums.TokenSm.from_u8 s.cheap_side = ok (some tok) ∧
    helpers.tax_derivation.derive_taxes v tok = ok tc ∧
    instructions.consume_randomness.consume_pause_end_slot s.pause_end_slot slot pauseSlots
      = ok (some pe) ∧
    ((helpers.carnage.is_carnage_triggered v = ok true ∧
      ∃ act tgt dl lk, helpers.carnage.get_carnage_action v (decide (0 < held.val)) = ok act ∧
        helpers.carnage.get_carnage_target v = ok tgt ∧
        U64.checked_add slot 300#u64 = some dl ∧ U64.checked_add slot 50#u64 = some lk ∧
        s' = { (consumeBase s tc pe) with
                 carnage_pending := true,
                 carnage_generation := s.current_epoch, carnage_action := caU8 act,
                 carnage_target := tokU8 tgt, carnage_deadline_slot := dl,
                 carnage_lock_slot := lk }) ∨
     (helpers.carnage.is_carnage_triggered v = ok false ∧
        s' = { (consumeBase s tc pe) with
                 carnage_pending := false, carnage_generation := 0#u32,
                 carnage_action := 0#u8, carnage_deadline_slot := 0#u64,
                 carnage_lock_slot := 0#u64 }))

theorem consume_ok_inv (ctx ctx' : ConsCtx)
    (h : instructions.consume_randomness.handler ctx = ok (.Ok (), ctx')) :
    ∃ c : anchor_lang.Clock, anchor_lang.Clock.get = ok (.Ok c) ∧
      ConsumeStep c.slot ctx.accounts.arb_config.data.pause_slots
        ctx.accounts.carnage_state.data.held_amount ctx.accounts.epoch_state.info.key
        ctx.accounts.randomness_account
        ctx.accounts.epoch_state.data ctx'.accounts.epoch_state.data ∧
      Fin ctx.accounts.staking_authority ctx.accounts.stake_pool ctx.accounts.staking_program
        ctx.bumps.staking_authority ctx.accounts.epoch_state.data.current_epoch := by
  unfold instructions.consume_randomness.handler at h
  cases hc : anchor_lang.Clock.get with
  | vis i k => simp [hc] at h
  | div => simp [hc] at h
  | ret rc =>
  cases rc with
  | Err e => simp [hc] at h
  | Ok c =>
  refine ⟨c, rfl, ?_⟩
  simp only [hc, bind_ok, es_res_branch_ok, es_deref, lift, es_key_eq, terminal_vrf_reason_eq,
    anchor_lang.AccountInfoData.impl.key, es_account_key] at h
  by_cases g1 : ctx.accounts.epoch_state.data.vrf_pending = true
  swap; · simp [g1] at h
  by_cases g2 : ctx.accounts.epoch_state.data.vrf_attempts > 0#u8
  swap; · simp [g1, g2] at h
  simp only [g1, g2, ite_true] at h
  generalize hr : (if 1200 ≤ c.slot.val - ctx.accounts.epoch_state.data.vrf_transition_start_slot.val then some 2#u8
      else if 3 ≤ ctx.accounts.epoch_state.data.vrf_attempts.val ∧ 300 < c.slot.val - ctx.accounts.epoch_state.data.vrf_request_slot.val then some 1#u8
      else none) = o at h
  cases o with
  | some r => simp at h
  | none =>
  simp only [core.option.Option.is_none, Option.isNone_none, ite_true] at h
  by_cases g3 : ctx.accounts.randomness_account.key = ctx.accounts.epoch_state.data.pending_randomness_account
  swap; · simp [g3] at h
  simp only [g3, decide_true, ite_true] at h
  cases hs : helpers.vrf.epoch_vrf_seed ctx.accounts.epoch_state.info.key
      ctx.accounts.epoch_state.data.genesis_slot ctx.accounts.epoch_state.data.current_epoch
      ctx.accounts.epoch_state.data.vrf_attempts with
  | vis i k => simp [hs] at h
  | div => simp [hs] at h
  | ret seed =>
  simp only [hs, bind_ok] at h
  rw [sbind_eq_ok_iff] at h
  obtain ⟨db, hdb, h⟩ := h
  simp only [anchor_lang.DataBorrow.Insts.CoreOpsTry_traitTry.branch, bind_ok] at h
  rw [sbind_eq_ok_iff] at h
  obtain ⟨sl, hsl, h⟩ := h
  rw [sbind_eq_ok_iff] at h
  obtain ⟨⟨r1, _⟩, hdes, h⟩ := h
  cases r1 with
  | Err e => simp [core.result.Result.map_err,
      instructions.consume_randomness.handler.closure.Insts.CoreOpsFunctionFnOnceTupleErrorEpochError.call_once] at h
  | Ok d =>
  simp at h
  simp only [core.result.Result.map_err, bind_ok, es_res_branch_ok,
    orao_solana_vrf.epoch_sm.state.RandomnessAccountData.impl.version,
    orao_solana_vrf.epoch_sm.state.RandomnessAccountData.impl.seed,
    orao_solana_vrf.epoch_sm.state.RandomnessAccountData.fulfilled_randomness] at h
  cases hv : d.version with
  | V1 => simp [hv, orao_solana_vrf.epoch_sm.state.RandomnessAccountVersion.Insts.CoreCmpPartialEqRandomnessAccountVersion.eq] at h
  | V2 =>
  simp only [hv, orao_solana_vrf.epoch_sm.state.RandomnessAccountVersion.Insts.CoreCmpPartialEqRandomnessAccountVersion.eq,
    bind_ok, ite_true] at h
  cases heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 d.seed seed with
  | vis i k => simp [heq] at h
  | div => simp [heq] at h
  | ret b =>
  cases b with
  | false => simp [heq] at h
  | true =>
  have hsd := arr_eq_of_true _ _ heq
  simp only [heq, bind_ok, ite_true, orao_solana_vrf.epoch_sm.state.RandomnessAccountData.fulfilled_randomness] at h
  cases hrn : d.randomness with
  | none => simp [hrn, core.option.Option.ok_or] at h
  | some rnd =>
  simp only [hrn, core.option.Option.ok_or, bind_ok, es_res_branch_ok] at h
  rw [sbind_eq_ok_iff] at h; obtain ⟨s1, -, h⟩ := h
  rw [sbind_eq_ok_iff] at h; obtain ⟨r4, -, h⟩ := h
  cases r4 with
  | Err e => simp [instructions.consume_randomness.handler.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorEpochError.call_once] at h
  | Ok v =>
  simp only [bind_ok, es_res_branch_ok, instructions.consume_randomness.MIN_VRF_BYTES] at h
  cases hf : fff_epoch_sm.state.enums.TokenSm.from_u8 ctx.accounts.epoch_state.data.cheap_side with
  | vis i k => simp [hf] at h
  | div => simp [hf] at h
  | ret ot =>
  cases ot with
  | none => simp [hf] at h
  | some tok =>
  simp only [hf, bind_ok, es_res_branch_ok] at h
  cases hd : helpers.tax_derivation.derive_taxes v tok with
  | vis i k => simp [hd] at h
  | div => simp [hd] at h
  | ret tc =>
  simp only [hd, bind_ok, tok_to_u8_eq] at h
  cases hp : instructions.consume_randomness.consume_pause_end_slot
      ctx.accounts.epoch_state.data.pause_end_slot c.slot ctx.accounts.arb_config.data.pause_slots with
  | vis i k => simp [hp] at h
  | div => simp [hp] at h
  | ret op =>
  cases op with
  | none => simp [hp] at h
  | some pe =>
  simp only [hp, bind_ok, es_res_branch_ok] at h
  cases hfin : helpers.staking.finalize_staking_epoch ctx.accounts.staking_authority
      ctx.accounts.stake_pool ctx.accounts.staking_program ctx.bumps.staking_authority
      ctx.accounts.epoch_state.data.current_epoch with
  | vis i k => simp [hfin] at h
  | div => simp [hfin] at h
  | ret rf =>
  cases rf with
  | Err e => simp [hfin] at h
  | Ok u =>
  simp only [hfin, bind_ok, es_res_branch_ok, show ((8#usize : Usize).val ≤ 32) from by decide,
    ite_true] at h
  have hfin' : Fin ctx.accounts.staking_authority ctx.accounts.stake_pool ctx.accounts.staking_program
      ctx.bumps.staking_authority ctx.accounts.epoch_state.data.current_epoch := by
    cases u; exact hfin
  have hg := And.intro (show ctx.accounts.epoch_state.data.vrf_pending = true from g1)
    (show 0 < ctx.accounts.epoch_state.data.vrf_attempts.val by simpa [UScalar.lt_equiv] using g2)
  have htr : helpers.vrf.terminal_vrf_reason c.slot ctx.accounts.epoch_state.data.vrf_transition_start_slot
      ctx.accounts.epoch_state.data.vrf_request_slot ctx.accounts.epoch_state.data.vrf_attempts = ok none := by
    rw [terminal_vrf_reason_eq, hr]
  cases hct : helpers.carnage.is_carnage_triggered v with
  | vis i k => simp [hct] at h
  | div => simp [hct] at h
  | ret b =>
  cases b with
  | false =>
    simp [hct] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨⟨hg.1, hg.2, htr, g3, seed, hs, d, rnd, ⟨db, sl, _, hdb, hsl, hdes⟩, hv, hsd, hrn, v, tok, tc, pe, hf, hd, hp,
      Or.inr ⟨hct, rfl⟩⟩, hfin'⟩
  | true =>
  simp only [hct, bind_ok, ite_true] at h
  cases hact : helpers.carnage.get_carnage_action v (decide (0 < ctx.accounts.carnage_state.data.held_amount.val)) with
  | vis i k => simp [hact] at h
  | div => simp [hact] at h
  | ret act =>
  cases htg : helpers.carnage.get_carnage_target v with
  | vis i k => simp [hact, htg] at h
  | div => simp [hact, htg] at h
  | ret tgt =>
  simp only [hact, htg, bind_ok, ca_to_u8_eq, tok_to_u8_eq, constants.CARNAGE_DEADLINE_SLOTS,
    constants.CARNAGE_LOCK_SLOTS] at h
  cases hdl : U64.checked_add c.slot 300#u64 with
  | none => simp [hdl] at h
  | some dl =>
  cases hlk : U64.checked_add c.slot 50#u64 with
  | none => simp [hdl, hlk] at h
  | some lk =>
  simp [hdl, hlk] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨⟨hg.1, hg.2, htr, g3, seed, hs, d, rnd, ⟨db, sl, _, hdb, hsl, hdes⟩, hv, hsd, hrn, v, tok, tc, pe, hf, hd, hp,
    Or.inl ⟨hct, act, tgt, dl, lk, hact, htg, hdl, hlk, rfl⟩⟩, hfin'⟩

/-! ## trigger_epoch_transition -/

/-- Three `if`s with the same `then` branch are one `if` on the disjunction. -/
theorem ite3 {α : Type} {A B G : Prop} [Decidable A] [Decidable B] [Decidable G] (T E : α) :
    (if A then T else if B then T else if G then T else E) = if (A ∨ B ∨ G) then T else E := by
  by_cases A <;> by_cases B <;> by_cases G <;> simp [*]

/-- What `trigger_epoch_transition` checks and writes (trigger_epoch_transition.rs:105-290):
    the epoch is due; the payer is a keeper wallet or the 300-slot grace has passed; no VRF and
    no Carnage pending and the last taxes confirmed; then the epoch number goes up by one, the
    new epoch starts at this slot, a pause runs to `slot + pause_slots`, and generation 1 is
    requested at the request account the seed for `(epoch + 1, attempt 1)` binds. -/
def TrigStep (slot : U64) (a : AC) (payer rkey key : anchor_lang.Pubkey) (s s' : ES) : Prop :=
  (s.epoch_start_slot.val + a.epoch_length_slots.val ≤ U64.max ∧
    s.epoch_start_slot.val + a.epoch_length_slots.val ≤ slot.val) ∧
  (payer = a.wallet_a ∨ payer = a.wallet_b ∨
    (s.epoch_start_slot.val + a.epoch_length_slots.val + 300 ≤ U64.max ∧
     s.epoch_start_slot.val + a.epoch_length_slots.val + 300 ≤ slot.val)) ∧
  s.vrf_pending = false ∧ s.taxes_confirmed = true ∧ s.carnage_pending = false ∧
  ∃ next seed pe, U32.checked_add s.current_epoch 1#u32 = some next ∧
    helpers.vrf.epoch_vrf_seed key s.genesis_slot next 1#u8 = ok seed ∧ ReqAddr seed rkey ∧
    U64.checked_add slot a.pause_slots = some pe ∧
    s' = { s with
      current_epoch := next, epoch_start_slot := slot, pause_end_slot := pe,
      vrf_request_slot := slot, vrf_transition_start_slot := slot, pending_seed_slot := slot,
      vrf_attempts := 1#u8, vrf_pending := true, taxes_confirmed := false,
      pending_randomness_account := rkey }

/-- The trigger bounty (trigger_epoch_transition.rs:295-320): with `need = 1_000_000 + rent
    minimum`, if the vault holds at least `need` the handler invoked a System transfer of
    exactly `TRIGGER_BOUNTY_LAMPORTS` = 1,000,000 from the vault to the payer, and that invoke
    returned Ok; otherwise it made no transfer. -/
def TrigBounty (vault payer : anchor_lang.AccountInfoData) : Prop :=
  ∃ rent rmin need,
    anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get
      = ok (.Ok rent) ∧
    anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize = ok rmin ∧
    U64.checked_add 1000000#u64 rmin = some need ∧
    (need.val ≤ vault.lamports.val →
      ∃ ix accs seeds,
        anchor_lang.solana_program.system_instruction.transfer vault.key payer.key 1000000#u64
          = ok ix ∧
        anchor_lang.solana_program.program.invoke_signed ix accs seeds = ok (.Ok ()))

abbrev TrigCtx := anchor_lang.Context instructions.trigger_epoch_transition.TriggerEpochTransition
  instructions.trigger_epoch_transition.TriggerEpochTransitionBumps

theorem trig_ok_inv (ctx ctx' : TrigCtx)
    (h : instructions.trigger_epoch_transition.handler ctx = ok (.Ok (), ctx')) :
    ∃ c : anchor_lang.Clock, anchor_lang.Clock.get = ok (.Ok c) ∧
      TrigStep c.slot ctx.accounts.arb_config.data ctx.accounts.payer.info.key
        ctx.accounts.randomness_account.key ctx.accounts.epoch_state.info.key
        ctx.accounts.epoch_state.data ctx'.accounts.epoch_state.data ∧
      TrigBounty ctx.accounts.carnage_sol_vault.info ctx.accounts.payer.info ∧
      ctx'.accounts.arb_config.data = ctx.accounts.arb_config.data := by
  unfold instructions.trigger_epoch_transition.handler at h
  cases hc : anchor_lang.Clock.get with
  | vis i k => simp [hc] at h
  | div => simp [hc] at h
  | ret rc =>
  cases rc with
  | Err e => simp [hc] at h
  | Ok c =>
  refine ⟨c, rfl, ?_⟩
  simp only [hc, bind_ok, es_res_branch_ok, es_deref, lift, es_signer_key, es_key_eq,
    is_epoch_due_eq, is_grace_open_eq, anchor_lang.SignerData.key,
    anchor_lang.AccountInfoData.impl.key, es_account_key] at h
  by_cases gd : ctx.accounts.epoch_state.data.epoch_start_slot.val + ctx.accounts.arb_config.data.epoch_length_slots.val ≤ U64.max ∧ ctx.accounts.epoch_state.data.epoch_start_slot.val + ctx.accounts.arb_config.data.epoch_length_slots.val ≤ c.slot.val
  swap; · simp [gd] at h
  simp only [gd, and_self, decide_true, ite_true, decide_eq_true_eq] at h
  rw [ite3] at h
  by_cases pay : (ctx.accounts.payer.info.key = ctx.accounts.arb_config.data.wallet_a ∨
      ctx.accounts.payer.info.key = ctx.accounts.arb_config.data.wallet_b ∨
      (ctx.accounts.epoch_state.data.epoch_start_slot.val + ctx.accounts.arb_config.data.epoch_length_slots.val + 300 ≤ U64.max ∧
       ctx.accounts.epoch_state.data.epoch_start_slot.val + ctx.accounts.arb_config.data.epoch_length_slots.val + 300 ≤ c.slot.val))
  swap; · simp only [pay, ite_false] at h; simp at h
  simp only [pay, ite_true] at h
  by_cases g1 : ctx.accounts.epoch_state.data.vrf_pending = true
  · simp [g1] at h
  by_cases g2 : ctx.accounts.epoch_state.data.taxes_confirmed = true
  swap; · simp [g1, g2] at h
  by_cases g3 : ctx.accounts.epoch_state.data.carnage_pending = true
  · simp [g1, g2, g3] at h
  simp only [g1, g2, g3, ite_true, ite_false, Bool.false_eq_true] at h
  cases hn : U32.checked_add ctx.accounts.epoch_state.data.current_epoch 1#u32 with
  | none => simp [hn, core.option.Option.ok_or] at h
  | some next =>
  simp only [hn, core.option.Option.ok_or, bind_ok, es_res_branch_ok] at h
  cases hs : helpers.vrf.epoch_vrf_seed ctx.accounts.epoch_state.info.key
      ctx.accounts.epoch_state.data.genesis_slot next 1#u8 with
  | vis i k => simp [hs] at h
  | div => simp [hs] at h
  | ret seed =>
  cases ho : constants.ORAO_VRF_PROGRAM_ID with
  | vis i k => simp [hs, ho] at h
  | div => simp [hs, ho] at h
  | ret oid =>
  cases hra : orao_solana_vrf.epoch_sm.randomness_account_address oid seed with
  | vis i k => simp [hs, ho, hra] at h
  | div => simp [hs, ho, hra] at h
  | ret exp =>
  by_cases hk : ctx.accounts.randomness_account.key = exp
  swap
  · simp [hs, ho, hra, hk, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default] at h
  simp only [hs, ho, hra, hk, bind_ok, bind_tc_ok, decide_not, not_true_eq_false, decide_false,
    core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default, es_key_eq, decide_true, Bool.not_true, Bool.false_eq_true,
    ite_false, anchor_lang.Program.to_account_info, anchor_lang.SignerData.to_account_info,
    anchor_lang.Account.to_account_info, anchor_lang.AccountInfoData.to_account_info] at h
  rw [sbind_eq_ok_iff] at h
  obtain ⟨cc, -, h⟩ := h
  rw [sbind_eq_ok_iff] at h
  obtain ⟨r2, -, h⟩ := h
  cases r2 with
  | Err e => simp at h
  | Ok u =>
  simp only [es_res_branch_ok, bind_ok] at h
  cases hpe : U64.checked_add c.slot ctx.accounts.arb_config.data.pause_slots with
  | none => simp [hpe] at h
  | some pe =>
  simp only [hpe, bind_ok, es_res_branch_ok, es_deref_mut] at h
  cases hrent : anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get with
  | vis i k => simp [hrent] at h
  | div => simp [hrent] at h
  | ret rr =>
  cases rr with
  | Err e => simp [hrent] at h
  | Ok rent =>
  simp only [hrent, bind_ok, es_res_branch_ok] at h
  cases hmin : anchor_lang.solana_program.rent.Rent.minimum_balance rent 0#usize with
  | vis i k => simp [hmin] at h
  | div => simp [hmin] at h
  | ret rmin =>
  simp only [hmin, bind_ok, anchor_lang.SignerData.lamports, constants.TRIGGER_BOUNTY_LAMPORTS] at h
  cases hneed : U64.checked_add 1000000#u64 rmin with
  | none => simp [hneed] at h
  | some need =>
  simp only [hneed, bind_ok, es_res_branch_ok] at h
  have hstep : TrigStep c.slot ctx.accounts.arb_config.data ctx.accounts.payer.info.key
      ctx.accounts.randomness_account.key ctx.accounts.epoch_state.info.key
      ctx.accounts.epoch_state.data
      { ctx.accounts.epoch_state.data with
        current_epoch := next, epoch_start_slot := c.slot, pause_end_slot := pe,
        vrf_request_slot := c.slot, vrf_transition_start_slot := c.slot, pending_seed_slot := c.slot,
        vrf_attempts := 1#u8, vrf_pending := true, taxes_confirmed := false,
        pending_randomness_account := ctx.accounts.randomness_account.key } :=
    ⟨gd, pay, by simpa using g1, g2, by simpa using g3, next, seed, pe, hn, hs, ⟨oid, ho, hk ▸ hra⟩,
      hpe, rfl⟩
  simp at h
  by_cases hb : need.val ≤ ctx.accounts.carnage_sol_vault.info.lamports.val
  · simp only [hb, ite_true] at h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨ix, hix, h⟩ := h
    rw [sbind_eq_ok_iff] at h
    obtain ⟨r6, hinv, h⟩ := h
    cases r6 with
    | Err e => simp at h
    | Ok u6 =>
    simp at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨?_, ⟨rent, rmin, need, hrent, hmin, hneed, fun _ => ⟨ix, _, _, hix, by cases u6; exact hinv⟩⟩, rfl⟩
    subst hk; exact hstep
  · simp only [hb, ite_false] at h
    simp at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨?_, ⟨rent, rmin, need, hrent, hmin, hneed, fun h' => absurd h' hb⟩, rfl⟩
    subst hk; exact hstep
end FffProofs.EpochSm
