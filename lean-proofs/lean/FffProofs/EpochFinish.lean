/- Targets 60 and 64, finished (batch epoch2). -/
import FffProofs.EpochTrace
import FffProofs.CarnageExpire
import FffProofs.StakingLast
import FffProofs.EpochSmTax
open Aeneas Aeneas.Std Result fff_epoch_sm

namespace FffProofs.EpochSm

/-- **Live code, forward.** `terminal_vrf_fallback` SUCCEEDS from any state with a pending VRF
    generation (attempts > 0, no Carnage pending) once the generation is 1,200 slots old, provided
    the clock returns and Staking's finalisation CPI returns Ok. No signer is checked. -/
theorem term_succeeds (ctx : TermCtx) (c : anchor_lang.Clock)
    (hc : anchor_lang.Clock.get = ok (.Ok c))
    (hp : ctx.accounts.epoch_state.data.vrf_pending = true)
    (ha : 0 < ctx.accounts.epoch_state.data.vrf_attempts.val)
    (hcp : ctx.accounts.epoch_state.data.carnage_pending = false)
    (hs : ctx.accounts.epoch_state.data.vrf_transition_start_slot.val + 1200 ≤ c.slot.val)
    (hF : Fin ctx.accounts.staking_authority ctx.accounts.stake_pool ctx.accounts.staking_program
        ctx.bumps.staking_authority ctx.accounts.epoch_state.data.current_epoch) :
    ∃ ctx', instructions.terminal_vrf_fallback.handler ctx = ok (.Ok (), ctx') := by
  have hr : 1200 ≤ c.slot.val - ctx.accounts.epoch_state.data.vrf_transition_start_slot.val := by
    omega
  unfold Fin at hF
  unfold instructions.terminal_vrf_fallback.handler
  simp [hc, hp, hcp, ha, terminal_vrf_reason_eq, hr, core.option.Option.ok_or, hF]

/-- While a VRF generation is pending, the epoch number is at least 1 (only a trigger sets
    `vrf_pending`, and every trigger raises the epoch). -/
theorem vrf_pending_epoch_pos {key : anchor_lang.Pubkey} {g : G} (h : Reach key g)
    (hp : g.es.vrf_pending = true) : 0 < g.es.current_epoch.val := by
  obtain ⟨s, slot, bump, hr⟩ := h
  revert hp
  induction hr with
  | refl => simp [g0, initES]
  | tail _ hs ih =>
    cases hs with
    | trig slot a payer rkey _ _ ht =>
      intro _
      obtain ⟨_, _, _, _, _, next, _, _, hn, _, _, _, rfl⟩ := ht
      have := ck32 _ _ _ hn
      show 0 < next.val
      have h1 : (1#u32 : U32).val = 1 := rfl
      omega
    | retry _ _ _ _ _ ht => intro hp; obtain ⟨_, _, _, _, _, _, rfl⟩ := ht; exact ih hp
    | cons _ _ _ _ _ ht =>
      intro hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := ht
      rcases hc with ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp [consumeBase] at hp
    | term _ _ ht => intro hp; obtain ⟨_, _, _, _, _, rfl⟩ := ht; simp at hp
    | act _ _ ht => intro hp; obtain ⟨_, _, rfl⟩ := ht; exact ih hp
    | setP => intro hp; exact ih hp
    | clrP => intro hp; exact ih hp
    | carn _ ht => intro hp; rcases ht with rfl | ⟨_, _, rfl⟩ <;> exact ih hp

/-! ## The Carnage model's view of the same account

The Carnage batch translated `expire_carnage` in its own crate (`FffCarnage`), whose
`EpochState` is a different Lean type with the same 32 fields (the same live struct,
`state/epoch_state.rs`, pinned in both crates). `toC` is the field-by-field correspondence:
the stated bridge between the two models. -/

/-- Field-by-field correspondence between the two Lean models of the live `EpochState`. -/
def toC (s : ES) : FffProofs.Carnage.ES :=
  { genesis_slot := s.genesis_slot, current_epoch := s.current_epoch,
    epoch_start_slot := s.epoch_start_slot, cheap_side := s.cheap_side,
    low_tax_bps := s.low_tax_bps, high_tax_bps := s.high_tax_bps,
    crime_buy_tax_bps := s.crime_buy_tax_bps, crime_sell_tax_bps := s.crime_sell_tax_bps,
    fraud_buy_tax_bps := s.fraud_buy_tax_bps, fraud_sell_tax_bps := s.fraud_sell_tax_bps,
    vrf_request_slot := s.vrf_request_slot, vrf_pending := s.vrf_pending,
    taxes_confirmed := s.taxes_confirmed, pending_randomness_account := s.pending_randomness_account,
    carnage_pending := s.carnage_pending, carnage_target := s.carnage_target,
    carnage_action := s.carnage_action, carnage_deadline_slot := s.carnage_deadline_slot,
    carnage_lock_slot := s.carnage_lock_slot, last_carnage_epoch := s.last_carnage_epoch,
    pause_end_slot := s.pause_end_slot, trading_paused := s.trading_paused,
    safety_version := s.safety_version, vrf_transition_start_slot := s.vrf_transition_start_slot,
    pending_seed_slot := s.pending_seed_slot, vrf_attempts := s.vrf_attempts,
    carnage_generation := s.carnage_generation, last_degraded_epoch := s.last_degraded_epoch,
    last_vrf_fallback_reason := s.last_vrf_fallback_reason, reserved := s.reserved,
    initialized := s.initialized, bump := s.bump }

theorem toC_injective {s t : ES} (h : toC s = toC t) : s = t := by
  cases s; cases t; simp only [toC, FffProofs.Carnage.ES] at h
  injection h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
    h23 h24 h25 h26 h27 h28 h29 h30 h31 h32
  subst_vars; rfl

/-- What a successful expiry leaves, in the Epoch model's terms. -/
def expiredSm (s : ES) : ES :=
  { s with carnage_pending := false, carnage_action := 0#u8, carnage_generation := 0#u32,
           carnage_deadline_slot := 0#u64, carnage_lock_slot := 0#u64 }

theorem toC_expired (s : ES) : toC (expiredSm s) = FffProofs.Carnage.expired (toC s) := rfl

/-- **Live code (the Carnage batch's `expire_carnage`), from any reachable state.** With a
    Carnage pending, at every slot from 1,500 after the VRF generation started, anyone calling
    `expire_carnage` with the current epoch as the generation succeeds; it leaves exactly
    `expiredSm` (Carnage cleared, nothing else changed), which is a run step (assumption CF holds
    for it), so the result is again reachable. -/
theorem expire_from_reach {key : anchor_lang.Pubkey} {g : G} (h : Reach key g)
    (hc : g.es.carnage_pending = true) (ctx : FffProofs.Carnage.ExpCtx)
    (hctx : ctx.accounts.epoch_state.data = toC g.es) (clk : fff_carnage.anchor_lang.Clock)
    (hclk : fff_carnage.anchor_lang.Clock.get = ok (.Ok clk))
    (hs : g.es.vrf_transition_start_slot.val + 1500 ≤ clk.slot.val) :
    fff_carnage.instructions.expire_carnage.handler ctx g.es.current_epoch =
      ok (.Ok (), { ctx with accounts := { ctx.accounts with
        epoch_state := { ctx.accounts.epoch_state with data := toC (expiredSm g.es) } } }) ∧
    Reach key ⟨expiredSm g.es, g.fin, g.trig, g.reqs⟩ ∧
    (expiredSm g.es).carnage_pending = false ∧
    (expiredSm g.es).vrf_pending = g.es.vrf_pending := by
  obtain ⟨hgen, hdl⟩ := carnage_deadline_bound h hc clk.slot hs
  have hok : FffProofs.Carnage.ExpireOK ctx.accounts.epoch_state.data g.es.current_epoch clk.slot := by
    rw [hctx]; exact ⟨rfl, hgen.symm, hdl⟩
  refine ⟨?_, ?_, rfl, rfl⟩
  · rw [FffProofs.Carnage.expire_ok ctx _ clk hclk hok, toC_expired, ← hctx]
  · obtain ⟨s0, sl, b, hr⟩ := h
    exact ⟨s0, sl, b, hr.tail (GStep.carn g _ (Or.inr ⟨hc, g.es.last_carnage_epoch, rfl⟩))⟩

/-- **Target 60.** From every reachable state, permissionless calls return the protocol to
    idle (no VRF pending, no Carnage pending) by slot `vrf_transition_start_slot + 1500`, i.e.
    within 1,500 slots of the trigger (or of the safety activation that started the generation):
    * VRF pending: from start + 1,200, `terminal_vrf_fallback` (no signer check) succeeds and
      leaves both flags clear; it needs only that Staking's finalisation CPI returns Ok
      (`staking_finalise_succeeds` below discharges that from the Staking model);
    * no VRF pending but a Carnage pending: from start + 1,500, `expire_carnage` succeeds and
      clears it;
    * neither: already idle.
    Each successor is again reachable. -/
theorem idle_within_1500 {key : anchor_lang.Pubkey} {g : G} (h : Reach key g) :
    -- VRF pending: terminal fallback
    (g.es.vrf_pending = true → ∀ (ctx : TermCtx) (c : anchor_lang.Clock),
      ctx.accounts.epoch_state.data = g.es → anchor_lang.Clock.get = ok (.Ok c) →
      g.es.vrf_transition_start_slot.val + 1200 ≤ c.slot.val →
      Fin ctx.accounts.staking_authority ctx.accounts.stake_pool ctx.accounts.staking_program
        ctx.bumps.staking_authority g.es.current_epoch →
      ∃ ctx', instructions.terminal_vrf_fallback.handler ctx = ok (.Ok (), ctx') ∧
        ctx'.accounts.epoch_state.data.vrf_pending = false ∧
        ctx'.accounts.epoch_state.data.carnage_pending = false ∧
        Reach key ⟨ctx'.accounts.epoch_state.data, g.es.current_epoch.val :: g.fin, g.trig, g.reqs⟩) ∧
    -- Carnage pending only: expire
    (g.es.vrf_pending = false → g.es.carnage_pending = true →
      ∀ (ctx : FffProofs.Carnage.ExpCtx) (clk : fff_carnage.anchor_lang.Clock),
      ctx.accounts.epoch_state.data = toC g.es →
      fff_carnage.anchor_lang.Clock.get = ok (.Ok clk) →
      g.es.vrf_transition_start_slot.val + 1500 ≤ clk.slot.val →
      ∃ s', fff_carnage.instructions.expire_carnage.handler ctx g.es.current_epoch =
          ok (.Ok (), { ctx with accounts := { ctx.accounts with
            epoch_state := { ctx.accounts.epoch_state with data := toC s' } } }) ∧
        s'.vrf_pending = false ∧ s'.carnage_pending = false ∧ Reach key ⟨s', g.fin, g.trig, g.reqs⟩) := by
  have hI := reach_inv h
  refine ⟨fun hp ctx c hg hc hs hF => ?_, fun hnv hcp ctx clk hctx hclk hs => ?_⟩
  · obtain ⟨v1, -⟩ := hI.vrf hp
    have hcp := hI.ph2 hp
    rw [← hg] at hp hcp hs hF v1
    obtain ⟨ctx', hok⟩ := term_succeeds ctx c hc hp (by omega) hcp hs hF
    obtain ⟨c', -, hts, -⟩ := term_ok_inv ctx ctx' hok
    have he := hts.2.2.2
    obtain ⟨_, -, he⟩ := he
    obtain ⟨s0, sl, b, hr⟩ := h
    refine ⟨ctx', hok, by rw [he], by rw [he], s0, sl, b, hr.tail ?_⟩
    have hts' : TermStep c'.slot g.es ctx'.accounts.epoch_state.data := hg ▸ hts
    have := GStep.term (key := key) g c'.slot _ hts'
    rw [← hg] at this ⊢; exact this
  · obtain ⟨hok, hR, hcl, hv⟩ := expire_from_reach h hcp ctx hctx clk hclk hs
    exact ⟨_, hok, by rw [hv, hnv], hcl, hR⟩

/-! ## Target 64: Epoch and Staking together

The Epoch model treats the finalisation CPI (`helpers::staking::finalize_staking_epoch`) as
opaque, and the Staking model has its own run (`FffProofs.Staking.SStep`). `JStep` runs them
side by side. Two assumptions, both named here:

* **CPI-1 (only Epoch finalises).** Staking's `update_cumulative` succeeds only when called by
  Epoch's finalisation CPI (the live account constraint: the `epoch_authority` signer must be
  the Epoch program's staking-authority PDA; Anchor constraints are not in the Aeneas model).
  In `JStep` every other Staking step must leave `last_update_epoch` unchanged, and
  `FffProofs.Staking.sstep_last` proves that this excludes exactly `update_cumulative`.
* **CPI-2 (the CPI is the handler).** A consume or terminal step that adds the current epoch to
  `fin` happened in a transaction whose Staking `update_cumulative(current_epoch)` returned Ok on
  the Staking pool (`JStep.fin`); conversely (`CpiFaithful`), when that handler would return Ok,
  the opaque CPI result `Fin` is Ok. -/

section Joint
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Epoch and Staking, one step at a time. -/
inductive JStep (key : anchor_lang.Pubkey) (m : Nat) :
    G × FffProofs.Staking.SWorld ι → G × FffProofs.Staking.SWorld ι → Prop
  /-- An Epoch step that finalises nothing (everything except consume and terminal). -/
  | plain (g g' : G) (w : FffProofs.Staking.SWorld ι) (hs : GStep key g g') (hf : g'.fin = g.fin) :
      JStep key m (g, w) (g', w)
  /-- Consume or terminal, with the Staking `update_cumulative(current_epoch)` it called (CPI-2). -/
  | fin (g g' : G) (w : FffProofs.Staking.SWorld ι) (hs : GStep key g g')
      (hf : g'.fin = g.es.current_epoch.val :: g.fin)
      (ctx ctx' : FffProofs.Staking.Ctx) (rc)
      (hclk : fff_staking.anchor_lang.Clock.get = ok rc)
      (hpool : ctx.accounts.stake_pool.data = w.pool)
      (h : fff_staking.instructions.update_cumulative.handler ctx g.es.current_epoch
        = ok (.Ok (), ctx')) :
      JStep key m (g, w) (g', ⟨ctx'.accounts.stake_pool.data, w.users, w.escrow⟩)
  /-- Any other live Staking step (claim, stake, unstake, deposit, outside); CPI-1. -/
  | staking (g : G) (w w' : FffProofs.Staking.SWorld ι) (hs : FffProofs.Staking.SStep m w w')
      (hl : w'.pool.last_update_epoch = w.pool.last_update_epoch) :
      JStep key m (g, w) (g, w')

/-- CPI-1 costs nothing beyond excluding direct `update_cumulative` calls: a Staking step that
    is not a successful `update_cumulative` always satisfies `JStep.staking`'s side condition. -/
theorem staking_side_condition (m : Nat) (w w' : FffProofs.Staking.SWorld ι)
    (hs : FffProofs.Staking.SStep m w w')
    (hnu : ¬ ∃ (ctx ctx' : FffProofs.Staking.Ctx) (epoch : U32),
      ctx.accounts.stake_pool.data = w.pool ∧
      fff_staking.instructions.update_cumulative.handler ctx epoch = ok (.Ok (), ctx') ∧
      w'.pool = ctx'.accounts.stake_pool.data) :
    w'.pool.last_update_epoch = w.pool.last_update_epoch := by
  rcases FffProofs.Staking.sstep_last m w w' hs with h | ⟨ctx, ctx', e, h1, h2, h3, -⟩
  · exact h
  · exact absurd ⟨ctx, ctx', e, h1, h2, h3⟩ hnu

/-- Reachable joint states: a fresh Epoch state and a fresh stake pool (invariant `SInv`, as
    `init_live_sinv` gives on the live `initialize_stake_pool`, which sets
    `last_update_epoch = 0`), then any run. -/
def JReach (key : anchor_lang.Pubkey) (m : Nat) (g : G) (w : FffProofs.Staking.SWorld ι) : Prop :=
  ∃ (s : ES) (slot : U64) (bump : U8) (w0 : FffProofs.Staking.SWorld ι), FffProofs.Staking.SInv m w0 ∧
    w0.pool.last_update_epoch.val = 0 ∧
    Relation.ReflTransGen (JStep key m) (g0 s slot bump, w0) (g, w)

/-- The Staking pool's last finalised epoch is 0 or one the Epoch run finalised. -/
def LastFin (g : G) (w : FffProofs.Staking.SWorld ι) : Prop :=
  w.pool.last_update_epoch.val = 0 ∨ w.pool.last_update_epoch.val ∈ g.fin

theorem jreach_parts {key : anchor_lang.Pubkey} {m : Nat} {g : G} {w : FffProofs.Staking.SWorld ι}
    (h : JReach key m g w) :
    Reach key g ∧ LastFin g w ∧
    ∃ w0, FffProofs.Staking.SInv m w0 ∧ Relation.ReflTransGen (FffProofs.Staking.SStep m) w0 w := by
  obtain ⟨s, slot, bump, w0, hI, hl0, hr⟩ := h
  suffices ∀ p, Relation.ReflTransGen (JStep key m) (g0 s slot bump, w0) p →
      Relation.ReflTransGen (GStep key) (g0 s slot bump) p.1 ∧ LastFin p.1 p.2 ∧
      Relation.ReflTransGen (FffProofs.Staking.SStep m) w0 p.2 by
    obtain ⟨a, b, c⟩ := this _ hr
    exact ⟨⟨s, slot, bump, a⟩, b, w0, hI, c⟩
  intro p hp
  induction hp with
  | refl => exact ⟨.refl, Or.inl hl0, .refl⟩
  | tail _ hs ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    cases hs with
    | plain g g' w hs hf =>
      refine ⟨ha.tail hs, ?_, hc⟩
      unfold LastFin at hb ⊢; rw [hf]; exact hb
    | fin g g' w hs hf ctx ctx' rc hclk hpool h =>
      refine ⟨ha.tail hs, ?_, hc.tail (FffProofs.Staking.SStep.updateCumulative w ctx ctx' _ rc
        hclk hpool h)⟩
      obtain ⟨-, -, hl, -⟩ := FffProofs.Staking.handler_ok_inv ctx ctx' _ rc hclk h
      right; simp only; rw [hl, hf]; exact List.mem_cons_self
    | staking g w w' hs hl =>
      refine ⟨ha, ?_, hc.tail hs⟩
      unfold LastFin at hb ⊢; rw [hl]; exact hb

/-- **Target 64.** In every reachable joint state with a VRF generation pending (the only
    states in which consume or terminal can run), the Staking pool's `last_update_epoch` is
    strictly below the epoch being finalised. -/
theorem pending_epoch_not_finalised {key : anchor_lang.Pubkey} {m : Nat} {g : G}
    {w : FffProofs.Staking.SWorld ι} (h : JReach key m g w) (hp : g.es.vrf_pending = true) :
    w.pool.last_update_epoch.val < g.es.current_epoch.val := by
  obtain ⟨hR, hL, -⟩ := jreach_parts h
  rcases hL with h0 | hm
  · rw [h0]; exact vrf_pending_epoch_pos hR hp
  · rcases (reach_inv hR).fin _ hm with hlt | ⟨-, hf⟩
    · exact hlt
    · rw [hp] at hf; cases hf

/-- **Target 64, the guard itself.** So the AlreadyUpdated rejection
    (`FffProofs.Staking.handler_rejects_stale_epoch`, condition `epoch ≤ last_update_epoch`)
    never fires on the finalisation CPI of a consume or terminal. -/
theorem already_updated_never_fires {key : anchor_lang.Pubkey} {m : Nat} {g : G}
    {w : FffProofs.Staking.SWorld ι} (h : JReach key m g w) (hp : g.es.vrf_pending = true)
    (ctx : FffProofs.Staking.Ctx) (hpool : ctx.accounts.stake_pool.data = w.pool) :
    ¬ g.es.current_epoch.val ≤ ctx.accounts.stake_pool.data.last_update_epoch.val := by
  have := pending_epoch_not_finalised h hp
  rw [hpool]; omega

/-- **Target 64, liveness.** The finalisation CPI's Staking handler succeeds outright, unless the
    lifetime `total_distributed` counter would pass u64::MAX (about 18.4 billion SOL in total). -/
theorem finalise_cpi_succeeds {key : anchor_lang.Pubkey} {m : Nat} {g : G}
    {w : FffProofs.Staking.SWorld ι} (h : JReach key m g w) (hp : g.es.vrf_pending = true)
    (ctx : FffProofs.Staking.Ctx) (hpool : ctx.accounts.stake_pool.data = w.pool)
    (c : fff_staking.anchor_lang.Clock) (hclk : fff_staking.anchor_lang.Clock.get = ok (.Ok c))
    (hD : w.pool.total_distributed.val + w.pool.pending_rewards.val ≤ U64.max) :
    ∃ ctx', fff_staking.instructions.update_cumulative.handler ctx g.es.current_epoch
      = ok (.Ok (), ctx') := by
  obtain ⟨-, -, w0, hI, hrun⟩ := jreach_parts h
  have hlt := pending_epoch_not_finalised h hp
  exact (FffProofs.Staking.run_consequences m w0 w hrun hI).2 ctx _ c hclk hpool
    (by rw [hpool]; exact hlt) hD

/-- CPI-2, the direction the liveness proof uses: if Staking's handler would succeed on these
    accounts for this epoch, the opaque CPI result Epoch sees is Ok. -/
def CpiFaithful (sa sp prog : anchor_lang.AccountInfoData) (bump : U8) (epoch : U32)
    (sctx : FffProofs.Staking.Ctx) : Prop :=
  (∃ ctx', fff_staking.instructions.update_cumulative.handler sctx epoch = ok (.Ok (), ctx')) →
    Fin sa sp prog bump epoch

/-- **Target 60 with the Staking CPI discharged.** From every reachable joint state with a VRF
    generation pending, `terminal_vrf_fallback` succeeds from slot start + 1,200 and leaves the
    protocol idle; the only assumptions left are CPI-2 and the lifetime-counter bound. -/
theorem terminal_live_joint {key : anchor_lang.Pubkey} {m : Nat} {g : G}
    {w : FffProofs.Staking.SWorld ι} (h : JReach key m g w) (hp : g.es.vrf_pending = true)
    (ctx : TermCtx) (c : anchor_lang.Clock) (hg : ctx.accounts.epoch_state.data = g.es)
    (hc : anchor_lang.Clock.get = ok (.Ok c))
    (hs : g.es.vrf_transition_start_slot.val + 1200 ≤ c.slot.val)
    (sctx : FffProofs.Staking.Ctx) (hpool : sctx.accounts.stake_pool.data = w.pool)
    (sc : fff_staking.anchor_lang.Clock) (hsc : fff_staking.anchor_lang.Clock.get = ok (.Ok sc))
    (hD : w.pool.total_distributed.val + w.pool.pending_rewards.val ≤ U64.max)
    (hcpi : CpiFaithful ctx.accounts.staking_authority ctx.accounts.stake_pool
      ctx.accounts.staking_program ctx.bumps.staking_authority g.es.current_epoch sctx) :
    ∃ ctx', instructions.terminal_vrf_fallback.handler ctx = ok (.Ok (), ctx') ∧
      ctx'.accounts.epoch_state.data.vrf_pending = false ∧
      ctx'.accounts.epoch_state.data.carnage_pending = false := by
  obtain ⟨hR, -, -⟩ := jreach_parts h
  have hF := hcpi (finalise_cpi_succeeds h hp sctx hpool sc hsc hD)
  obtain ⟨ctx', hok, h1, h2, -⟩ := (idle_within_1500 hR).1 hp ctx c hg hc hs hF
  exact ⟨ctx', hok, h1, h2⟩

end Joint

/-! ## Non-vacuity -/

/-- **Witness for 64.** A real joint run (live `initialize_stake_pool` for the pool, then a
    live trigger) reaches a state with a VRF generation pending, so the 64 theorems are about
    reachable states, not an empty set. (Same hypotheses as `witness_run` and
    `FffProofs.Staking.trace_not_vacuous`: the opaque seed/address derivations and token CPI
    return.) -/
theorem joint_not_vacuous (key rkey : anchor_lang.Pubkey) (s : ES) (bump : U8) (a : AC)
    (ha : ArbReach a)
    (hlen : a.epoch_length_slots.val = 150) (hps : a.pause_slots.val = 0)
    (seed : Array U8 32#usize)
    (hseed : helpers.vrf.epoch_vrf_seed key 0#u64 1#u32 1#u8 = ok seed)
    (haddr : ReqAddr seed rkey)
    (c : fff_staking.anchor_lang.Clock) (hclk : fff_staking.anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, fff_staking.helpers.transfer.transfer_checked_with_hook
      a b d e f g h i j = ok (.Ok ())) :
    ∃ (g : G) (w : FffProofs.Staking.SWorld Unit), JReach key 0 g w ∧
      g.es.vrf_pending = true ∧ g.es.current_epoch.val = 1 ∧ w.pool.last_update_epoch.val = 0 := by
  obtain ⟨-, -, -, -, hI, -, -⟩ := FffProofs.Staking.trace_not_vacuous c hclk hcpi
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
    ⟨by simp [s0, initES, hlen, U64.max, U64.numBits], Or.inl rfl, rfl, rfl, rfl, 1#u32, seed, pe,
      hn, hseed, haddr, hpe, rfl⟩
  have hstep := JStep.plain (ι := Unit) (m := 0) (g0 s 0#u64 bump) _
    ⟨FffProofs.Staking.Witness.pool0, fun _ => FffProofs.Staking.Witness.user0, 0⟩
    (GStep.trig (key := key) (g0 s 0#u64 bump) 150#u64 a a.wallet_a rkey s1 ha ht) rfl
  refine ⟨_, _, ⟨s, 0#u64, bump, _, hI, ?_, Relation.ReflTransGen.single hstep⟩, rfl, rfl, ?_⟩ <;>
    simp [FffProofs.Staking.Witness.pool0]

/-- `joint_not_vacuous` with the ArbConfig made by a real `initialize_arb_config` call
    (`arb_witness`). -/
theorem joint_not_vacuous_full (actx : InitArbCtx) (cl : anchor_lang.Clock)
    (hcl : anchor_lang.Clock.get = ok (.Ok cl)) (hpk : actx.accounts.payer.info.key = keyOf 1#u8)
    (key rkey : anchor_lang.Pubkey) (s : ES) (bump : U8) (seed : Array U8 32#usize)
    (hseed : helpers.vrf.epoch_vrf_seed key 0#u64 1#u32 1#u8 = ok seed)
    (haddr : ReqAddr seed rkey)
    (c : fff_staking.anchor_lang.Clock) (hclk : fff_staking.anchor_lang.Clock.get = ok (.Ok c))
    (hcpi : ∀ a b d e f g h i j, fff_staking.helpers.transfer.transfer_checked_with_hook
      a b d e f g h i j = ok (.Ok ())) :
    ∃ (g : G) (w : FffProofs.Staking.SWorld Unit), JReach key 0 g w ∧
      g.es.vrf_pending = true ∧ g.es.current_epoch.val = 1 ∧ w.pool.last_update_epoch.val = 0 := by
  obtain ⟨a, ha, hlen, hps⟩ := arb_witness actx cl hcl hpk
  exact joint_not_vacuous key rkey s bump a ha hlen hps seed hseed haddr c hclk hcpi

/-! ## Non-vacuity of the Carnage leg of target 60 -/

theorem ok_of_spec {α : Type} {x : Result α} {p : α → Prop} (h : WP.spec x p) :
    ∃ v, x = ok v ∧ p v := by
  cases x with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).1 h⟩
  | vis e k => exact absurd h (by rw [WP.spec_vis]; exact id)
  | div => exact absurd h (by rw [WP.spec_div]; exact id)

/-- Carnage fires iff VRF byte 5 is below 11 (live `is_carnage_triggered`). -/
theorem carnage_triggered_spec (v : Array U8 32#usize) :
    helpers.carnage.is_carnage_triggered v ⦃ b => b = decide ((v.val[5]!).val < 11) ⦄ := by
  unfold helpers.carnage.is_carnage_triggered
  have hlen : v.val.length = 32 := by have := v.property; simpa using this
  step* <;> simp_all [WP.spec_ok, hlen, constants.CARNAGE_TRIGGER_THRESHOLD]

/-- **Witness for the expire leg of 60.** Genesis, a trigger at slot 150, then a consume at
    slot 151 whose VRF bytes fire Carnage: a reachable state with Carnage pending (and no VRF
    pending), so `expire_from_reach` and the second half of `idle_within_1500` are not about an
    empty set. Hypotheses: an ArbConfig reached by live calls, and the opaque seed hash, ORAO
    address derivation, account read and ORAO deserialisation returning (the account read
    returns the request for this epoch's seed, with randomness revealed). -/
theorem carnage_pending_reachable (key rkey : anchor_lang.Pubkey) (s : ES) (bump : U8) (a : AC)
    (ha : ArbReach a) (hlen : a.epoch_length_slots.val = 150) (hps : a.pause_slots.val = 0)
    (seed : Array U8 32#usize)
    (hseed : helpers.vrf.epoch_vrf_seed key 0#u64 1#u32 1#u8 = ok seed)
    (haddr : ReqAddr seed rkey)
    (racct : anchor_lang.AccountInfoData) (hk : racct.key = rkey)
    (d : orao_solana_vrf.epoch_sm.state.RandomnessAccountData) (rnd : Array U8 64#usize)
    (hR : ReadsRequest racct d) (hv : d.version = .V2) (hds : d.seed = seed)
    (hrnd : d.randomness = some rnd) :
    ∃ g, Reach key g ∧ g.es.carnage_pending = true ∧ g.es.vrf_pending = false ∧
      g.es.current_epoch.val = 1 ∧ g.es.carnage_generation = g.es.current_epoch := by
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
    ⟨by simp [s0, initES, hlen, U64.max, U64.numBits], Or.inl rfl, rfl, rfl, rfl, 1#u32, seed, pe,
      hn, hseed, haddr, hpe, rfl⟩
  -- the consume at slot 151, VRF bytes all zero, pause_slots 0, no Carnage holdings
  let zv : Array U8 32#usize := Array.repeat 32#usize 0#u8
  have hz : (zv.val[5]!) = 0#u8 := by simp [zv, Array.repeat_val]
  obtain ⟨tc, htc, -⟩ := ok_of_spec (FffProofs.EpochSmTax.derive_taxes_spec zv .Crime)
  obtain ⟨act, hact, -⟩ := ok_of_spec (FffProofs.EpochSmTax.carnage_action_spec zv false)
  obtain ⟨tgt, htgt, -⟩ := ok_of_spec (FffProofs.EpochSmTax.carnage_target_spec zv)
  obtain ⟨b, htr, hb⟩ := ok_of_spec (carnage_triggered_spec zv)
  have hb' : b = true := by rw [hb, hz]; decide
  subst hb'
  obtain ⟨pe2, hpe2, -⟩ := ck_add_of_le 151#u64 a.pause_slots (by simp [hps, U64.max, U64.numBits])
  obtain ⟨dl, hdl, -⟩ := ck_add_of_le 151#u64 300#u64 (by simp [U64.max, U64.numBits])
  obtain ⟨lk, hlk, -⟩ := ck_add_of_le 151#u64 50#u64 (by simp [U64.max, U64.numBits])
  let pe3 := core.cmp.impls.OrdU64.max pe2 s1.pause_end_slot
  let s2 : ES := { (consumeBase s1 tc pe3) with
      carnage_pending := true, carnage_generation := s1.current_epoch,
      carnage_action := caU8 act, carnage_target := tokU8 tgt, carnage_deadline_slot := dl,
      carnage_lock_slot := lk }
  have hheld : decide (0 < (0#u64 : U64).val) = false := by simp
  have hc : ConsumeStep 151#u64 a.pause_slots 0#u64 key racct s1 s2 :=
    ⟨rfl, by simp [s1], by rw [terminal_vrf_reason_eq]; simp [s1], by rw [hk],
      seed, hseed, d, rnd, hR, hv, hds, hrnd, zv, .Crime, tc, pe3,
      rfl, htc,
      by rw [consume_pause_end_slot_eq, hpe2],
      Or.inl ⟨htr, act, tgt, dl, lk, by rw [hheld]; exact hact, htgt, hdl, hlk, rfl⟩⟩
  have h1 := GStep.trig (key := key) (g0 s 0#u64 bump) 150#u64 a a.wallet_a rkey s1 ha ht
  have h2 : GStep key ⟨s1, (g0 s 0#u64 bump).fin,
      (s1.current_epoch.val, (150#u64 : U64).val) :: (g0 s 0#u64 bump).trig,
      (s1.current_epoch.val, 1) :: (g0 s 0#u64 bump).reqs⟩ _ :=
    GStep.cons _ 151#u64 a.pause_slots 0#u64 racct s2 hc
  exact ⟨_, ⟨s, 0#u64, bump, (Relation.ReflTransGen.single h1).tail h2⟩, rfl, rfl, rfl, rfl⟩

end FffProofs.EpochSm
