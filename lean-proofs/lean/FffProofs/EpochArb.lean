/- Targets 69 and 70 on the live ArbConfig instructions (programs/epoch-program/src/instructions/
   initialize_arb_config.rs, update_arb_config.rs, accept_arb_config_authority.rs and
   state/arb_config.rs, 09fa2c6fc, byte-identical copies in rust/fff_epoch_sm, pinned).

   Anchor account constraints run before a handler and are not in the model. Where a theorem
   needs one it is a named hypothesis:
   * `update_arb_config`: `authority.key() == arb_config.authority` (update_arb_config.rs:149);
   * `initialize_arb_config`: the payer is the program's upgrade authority and signed; we assume
     only that the payer key is not the all-zero key (`hpayer`), since the handler does not check
     it (the upgrade authority is a real signing key).
   The clock read (`Clock::get`) is `opaque`: every theorem holds for any value it returns. -/
import FffProofs.EpochHelpers
open Aeneas Aeneas.Std Result fff_epoch_sm

namespace FffProofs.EpochSm

theorem no_zero_make_spec {n : Usize} (l : List anchor_lang.Pubkey) (hl : l.length = n.val) :
    fff_epoch_sm.state.arb_config.validate_no_zero_pubkeys (Array.to_slice (Array.make n l hl))
      = ok (if ∀ k ∈ l, k ≠ zeroKey then .Ok () else .Err ()) := by
  rw [no_zero_spec]; simp [NoZero, Array.to_slice]

/-- The ArbConfig invariant (target 69): numeric bounds, no zero role, roles separated
    (`wallet_a = wallet_b` allowed). `pending_authority` is excluded: zero there means "no
    transfer pending", and acceptance re-checks it. -/
def ArbInv (ac : AC) : Prop :=
  BoundsOK ac.pause_slots ac.epoch_length_slots ∧
  ac.authority ≠ zeroKey ∧ ac.wallet_a ≠ zeroKey ∧ ac.wallet_b ≠ zeroKey ∧
  ac.pause_authority ≠ zeroKey ∧ ac.pause_tripwire ≠ zeroKey ∧
  RolesDistinct ac.authority ac.wallet_a ac.wallet_b ac.pause_authority ac.pause_tripwire

abbrev InitArbCtx := anchor_lang.Context instructions.initialize_arb_config.InitializeArbConfig
  instructions.initialize_arb_config.InitializeArbConfigBumps
abbrev UpdArbCtx := anchor_lang.Context instructions.update_arb_config.UpdateArbConfig
  instructions.update_arb_config.UpdateArbConfigBumps
abbrev AccArbCtx := anchor_lang.Context
  instructions.accept_arb_config_authority.AcceptArbConfigAuthority
  instructions.accept_arb_config_authority.AcceptArbConfigAuthorityBumps

/-- Inversion of the live `initialize_arb_config`: what success implies. -/
theorem init_arb_ok_inv (ctx ctx' : InitArbCtx) (wa wb : anchor_lang.Pubkey) (ps len : U64)
    (pa pt : anchor_lang.Pubkey)
    (h : instructions.initialize_arb_config.handler ctx wa wb ps len pa pt = ok (.Ok (), ctx')) :
    BoundsOK ps len ∧ wa ≠ zeroKey ∧ wb ≠ zeroKey ∧ pa ≠ zeroKey ∧ pt ≠ zeroKey ∧
    RolesDistinct ctx.accounts.payer.info.key wa wb pa pt ∧
    ctx'.accounts.arb_config.data =
      ({ ctx.accounts.arb_config.data with
          authority := ctx.accounts.payer.info.key
          pending_authority := zeroKey
          wallet_a := wa
          wallet_b := wb
          pause_authority := pa
          pause_tripwire := pt
          pause_slots := ps
          epoch_length_slots := len
          bump := ctx.bumps.arb_config
          reserved := Array.repeat 64#usize 0#u8 } : AC) := by
  unfold instructions.initialize_arb_config.handler at h
  simp only [bounds_spec, no_zero_make_spec, role_overlap_spec, bind_ok, lift, es_signer_key,
    es_deref_mut, es_default_key, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  split_ifs at h with hb hz hr <;> simp at h
  cases hc : anchor_lang.Clock.get with
  | ret rc =>
    cases rc with
    | Err e => simp [hc] at h
    | Ok c =>
      simp [hc] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨hb, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hr, rfl⟩
  | vis i k => simp [hc] at h
  | div => simp [hc] at h

/-- The ArbConfig that `update_arb_config` writes, for arguments `g` over current config `c`. -/
def updated (c : AC) (g : instructions.update_arb_config.UpdateArbConfigArgs) : AC :=
  { c with
    pending_authority := g.new_authority.getD c.pending_authority
    wallet_a := g.new_wallet_a.getD c.wallet_a
    wallet_b := g.new_wallet_b.getD c.wallet_b
    pause_authority := g.new_pause_authority.getD c.pause_authority
    pause_tripwire := g.new_pause_tripwire.getD c.pause_tripwire
    pause_slots := g.new_pause_slots.getD c.pause_slots
    epoch_length_slots := g.new_epoch_length_slots.getD c.epoch_length_slots }

@[simp] theorem unwrap_or_getD {T : Type} (o : Option T) (d : T) :
    core.option.Option.unwrap_or o d = o.getD d := by cases o <;> rfl

/-- Inversion of the live `update_arb_config`: success means the WHOLE resulting config
    passed the bounds, no-zero and role checks (with the unchanged authority), a nonzero
    proposed authority passed the role check too, and exactly `updated` is written. The active
    `authority` field is never written. -/
theorem update_arb_ok_inv (ctx ctx' : UpdArbCtx)
    (g : instructions.update_arb_config.UpdateArbConfigArgs)
    (h : instructions.update_arb_config.handler ctx g = ok (.Ok (), ctx')) :
    let c := ctx.accounts.arb_config.data
    let n := updated c g
    BoundsOK n.pause_slots n.epoch_length_slots ∧ c.authority ≠ zeroKey ∧
    n.wallet_a ≠ zeroKey ∧ n.wallet_b ≠ zeroKey ∧ n.pause_authority ≠ zeroKey ∧
    n.pause_tripwire ≠ zeroKey ∧
    RolesDistinct c.authority n.wallet_a n.wallet_b n.pause_authority n.pause_tripwire ∧
    (∀ p, g.new_authority = some p → p ≠ zeroKey →
      RolesDistinct p n.wallet_a n.wallet_b n.pause_authority n.pause_tripwire) ∧
    ctx'.accounts.arb_config.data = n := by
  intro c n
  unfold instructions.update_arb_config.handler at h
  simp only [es_deref, es_deref_mut, bind_ok] at h
  unfold instructions.update_arb_config.validate_resulting_config at h
  simp only [bounds_spec, no_zero_make_spec, role_overlap_spec, bind_ok, lift, es_default_key,
    unwrap_or_getD, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, es_key_eq] at h
  split_ifs at h with hb hz hr <;> simp at h
  cases hna : g.new_authority with
  | none =>
    simp only [hna] at h
    cases hc : anchor_lang.Clock.get with
    | ret rc =>
      cases rc with
      | Err e => simp [hc] at h
      | Ok cl =>
        simp [hc] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨hb, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, hr, by simp, ?_⟩
        simp [n, c, updated, hna]
    | vis i k => simp [hc] at h
    | div => simp [hc] at h
  | some p =>
    simp only [hna] at h
    by_cases hp : p = zeroKey
    · simp only [hp, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
      cases hc : anchor_lang.Clock.get with
      | ret rc =>
        cases rc with
        | Err e => simp [hc] at h
        | Ok cl =>
          simp [hc] at h
          obtain ⟨-, rfl⟩ := h
          refine ⟨hb, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, hr, ?_, ?_⟩
          · intro q hq hq0; simp at hq; subst hq; exact absurd hp hq0
          · simp [n, c, updated, hna, hp]
      | vis i k => simp [hc] at h
      | div => simp [hc] at h
    · simp only [hp, decide_false, Bool.not_false, ite_true, no_zero_make_spec, role_overlap_spec,
        bind_ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq, lift, not_false_eq_true,
        es_res_branch_ok] at h
      split_ifs at h with h0 hr2 <;> (try contradiction) <;> simp at h
      cases hc : anchor_lang.Clock.get with
      | ret rc =>
        cases rc with
        | Err e => simp [hc] at h
        | Ok cl =>
          simp [hc] at h
          obtain ⟨-, rfl⟩ := h
          refine ⟨hb, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2, hr, ?_, ?_⟩
          · intro q hq _; simp at hq; subst hq; exact hr2
          · simp [n, c, updated, hna]
      | vis i k => simp [hc] at h
      | div => simp [hc] at h

/-- Inversion of the live `accept_arb_config_authority`: success means a transfer was pending
    (nonzero), the signer IS the pending key, the signer passes the role check, and the only
    writes are `authority := signer` and `pending_authority := 0`. -/
theorem accept_arb_ok_inv (ctx ctx' : AccArbCtx)
    (h : instructions.accept_arb_config_authority.handler ctx = ok (.Ok (), ctx')) :
    let c := ctx.accounts.arb_config.data
    let s := ctx.accounts.new_authority.info.key
    c.pending_authority ≠ zeroKey ∧ s = c.pending_authority ∧
    RolesDistinct s c.wallet_a c.wallet_b c.pause_authority c.pause_tripwire ∧
    ctx'.accounts.arb_config.data = { c with authority := s, pending_authority := zeroKey } := by
  intro c s
  unfold instructions.accept_arb_config_authority.handler at h
  unfold instructions.accept_arb_config_authority.validate_acceptance at h
  simp only [es_signer_key, es_deref, es_deref_mut, bind_ok, es_default_key, role_overlap_spec,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, es_key_eq] at h
  split_ifs at h with h1 h2 <;> simp at h
  by_cases h0 : ctx.accounts.arb_config.data.pending_authority = zeroKey
  · simp [h0] at h
  simp only [h0, ite_false, es_res_branch_ok, bind_ok] at h
  cases hc : anchor_lang.Clock.get with
  | ret rc =>
    cases rc with
    | Err e => simp [hc] at h
    | Ok cl =>
      simp [hc] at h
      obtain ⟨-, rfl⟩ := h
      simp at h1
      exact ⟨h0, h1, h2, rfl⟩
  | vis i k => simp [hc] at h
  | div => simp [hc] at h

/-! ## Target 69: the invariant holds after every ArbConfig instruction -/

theorem init_arb_inv (ctx ctx' : InitArbCtx) (wa wb : anchor_lang.Pubkey) (ps len : U64)
    (pa pt : anchor_lang.Pubkey) (hpayer : ctx.accounts.payer.info.key ≠ zeroKey)
    (h : instructions.initialize_arb_config.handler ctx wa wb ps len pa pt = ok (.Ok (), ctx')) :
    ArbInv ctx'.accounts.arb_config.data ∧ ctx'.accounts.arb_config.data.pending_authority = zeroKey := by
  obtain ⟨hb, h1, h2, h3, h4, hr, he⟩ := init_arb_ok_inv ctx ctx' wa wb ps len pa pt h
  rw [he]; exact ⟨⟨hb, hpayer, h1, h2, h3, h4, hr⟩, rfl⟩

theorem update_arb_inv (ctx ctx' : UpdArbCtx) (g : instructions.update_arb_config.UpdateArbConfigArgs)
    (h : instructions.update_arb_config.handler ctx g = ok (.Ok (), ctx')) :
    ArbInv ctx'.accounts.arb_config.data ∧
    ctx'.accounts.arb_config.data.authority = ctx.accounts.arb_config.data.authority := by
  obtain ⟨hb, h0, h1, h2, h3, h4, hr, -, he⟩ := update_arb_ok_inv ctx ctx' g h
  rw [he]; exact ⟨⟨hb, h0, h1, h2, h3, h4, hr⟩, rfl⟩

theorem accept_arb_inv (ctx ctx' : AccArbCtx) (hinv : ArbInv ctx.accounts.arb_config.data)
    (h : instructions.accept_arb_config_authority.handler ctx = ok (.Ok (), ctx')) :
    ArbInv ctx'.accounts.arb_config.data ∧
    ctx'.accounts.arb_config.data.authority = ctx.accounts.arb_config.data.pending_authority ∧
    ctx'.accounts.arb_config.data.pending_authority = zeroKey := by
  obtain ⟨hp, hs, hr, he⟩ := accept_arb_ok_inv ctx ctx' h
  obtain ⟨hb, -, h1, h2, h3, h4, -⟩ := hinv
  rw [he]; exact ⟨⟨hb, hs ▸ hp, h1, h2, h3, h4, hr⟩, hs, rfl⟩

/-! ## Target 70: no lock-out. A pending transfer can always be cancelled. -/

/-- The cancel arguments: `new_authority = Some(Pubkey::default())`, nothing else. -/
def cancelArgs : instructions.update_arb_config.UpdateArbConfigArgs :=
  ⟨some zeroKey, none, none, none, none, none, none⟩

/-- From ANY ArbConfig satisfying the invariant, the authority's cancel call succeeds (given only
    that the clock read succeeds) and clears the pending key, changing nothing else. -/
theorem cancel_always_succeeds (ctx : UpdArbCtx) (cl : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok cl)) (hinv : ArbInv ctx.accounts.arb_config.data) :
    ∃ ctx', instructions.update_arb_config.handler ctx cancelArgs = ok (.Ok (), ctx') ∧
      ctx'.accounts.arb_config.data =
        { ctx.accounts.arb_config.data with pending_authority := zeroKey } := by
  obtain ⟨hb, h0, h1, h2, h3, h4, hr⟩ := hinv
  unfold instructions.update_arb_config.handler
    instructions.update_arb_config.validate_resulting_config
  simp [bounds_spec, no_zero_make_spec, role_overlap_spec, lift, cancelArgs, hb, h0, h1, h2, h3,
    h4, hr, core.cmp.PartialEq.ne.default, core.cmp.PartialEq.ne.trait_default, hclk]

/-! ## Target 71: who can set and clear the trading pause -/

abbrev SetPauseCtx := anchor_lang.Context instructions.set_trading_pause.SetTradingPause
  instructions.set_trading_pause.SetTradingPauseBumps
abbrev ClearPauseCtx := anchor_lang.Context instructions.clear_trading_pause.ClearTradingPause
  instructions.clear_trading_pause.ClearTradingPauseBumps

/-- `set_trading_pause` succeeds only for the pause authority or the tripwire; its only write is
    `trading_paused := true` (a no-op if already paused); the ArbConfig is unchanged. -/
theorem set_pause_ok_inv (ctx ctx' : SetPauseCtx)
    (h : instructions.set_trading_pause.handler ctx = ok (.Ok (), ctx')) :
    (ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.pause_authority ∨
      ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.pause_tripwire) ∧
    ctx'.accounts.epoch_state.data = { ctx.accounts.epoch_state.data with trading_paused := true } ∧
    ctx'.accounts.arb_config.data = ctx.accounts.arb_config.data := by
  unfold instructions.set_trading_pause.handler
    instructions.set_trading_pause.is_authorized_setter
    instructions.set_trading_pause.pause_set_changes_state at h
  simp only [es_signer_key, es_deref, es_deref_mut, bind_ok, es_key_eq] at h
  by_cases ha : ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.pause_authority <;>
    by_cases ht : ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.pause_tripwire <;>
    simp only [ha, ht, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] at h <;>
    (try simp at h) <;>
    (by_cases hp : ctx.accounts.epoch_state.data.trading_paused = true <;>
      simp only [hp, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
        Bool.not_true, Bool.not_false, decide_not] at h) <;>
    (try (simp at h; obtain ⟨-, rfl⟩ := h; refine ⟨by simp [ha, ht], ?_, rfl⟩;
          cases hd : ctx.accounts.epoch_state.data; simp_all)) <;>
    (cases hc : anchor_lang.Clock.get with
      | ret rc => cases rc with
        | Err e => simp [hc] at h
        | Ok cl => simp [hc] at h; obtain ⟨-, rfl⟩ := h; exact ⟨by simp [ha, ht], rfl, rfl⟩
      | vis i k => simp [hc] at h
      | div => simp [hc] at h)

/-- `clear_trading_pause` succeeds only for the pause authority; its only write is
    `trading_paused := false`. -/
theorem clear_pause_ok_inv (ctx ctx' : ClearPauseCtx)
    (h : instructions.clear_trading_pause.handler ctx = ok (.Ok (), ctx')) :
    ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.pause_authority ∧
    ctx'.accounts.epoch_state.data = { ctx.accounts.epoch_state.data with trading_paused := false } ∧
    ctx'.accounts.arb_config.data = ctx.accounts.arb_config.data := by
  unfold instructions.clear_trading_pause.handler
    instructions.clear_trading_pause.is_authorized_clearer
    instructions.clear_trading_pause.pause_clear_changes_state at h
  simp only [es_signer_key, es_deref, es_deref_mut, bind_ok, es_key_eq] at h
  by_cases ha : ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.pause_authority <;>
    simp only [ha, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] at h <;>
    (try simp at h)
  by_cases hp : ctx.accounts.epoch_state.data.trading_paused = true <;>
    simp only [hp, ite_true, ite_false, Bool.false_eq_true] at h
  · cases hc : anchor_lang.Clock.get with
    | ret rc => cases rc with
      | Err e => simp [hc] at h
      | Ok cl => simp [hc] at h; obtain ⟨-, rfl⟩ := h; exact ⟨ha, rfl, rfl⟩
    | vis i k => simp [hc] at h
    | div => simp [hc] at h
  · simp at h; obtain ⟨-, rfl⟩ := h; refine ⟨ha, ?_, rfl⟩
    cases hd : ctx.accounts.epoch_state.data; simp_all

/-- Target 71: under the ArbConfig invariant, the tripwire can never clear the pause, and
    neither keeper wallet can set it. -/
theorem tripwire_cannot_clear (ctx ctx' : ClearPauseCtx) (hinv : ArbInv ctx.accounts.arb_config.data)
    (hs : ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.pause_tripwire) :
    instructions.clear_trading_pause.handler ctx ≠ ok (.Ok (), ctx') := by
  intro h
  have := (clear_pause_ok_inv ctx ctx' h).1
  exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (this ▸ hs)

theorem wallet_cannot_set (ctx ctx' : SetPauseCtx) (hinv : ArbInv ctx.accounts.arb_config.data)
    (hs : ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.wallet_a ∨
          ctx.accounts.signer.info.key = ctx.accounts.arb_config.data.wallet_b) :
    instructions.set_trading_pause.handler ctx ≠ ok (.Ok (), ctx') := by
  intro h
  obtain ⟨hr, -⟩ := set_pause_ok_inv ctx ctx' h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h5, h6, h7, h8, -⟩ := hinv
  rcases hs with hs | hs <;> rcases hr with hr | hr <;> rw [hs] at hr
  · exact h5 hr
  · exact h6 hr
  · exact h7 hr
  · exact h8 hr

end FffProofs.EpochSm
