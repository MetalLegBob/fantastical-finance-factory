/- Targets 50 (second half) and 57 (expiry side): `expire_carnage::handler` on live code
   (expire_carnage.rs:67-128, fully translated, no placeholders). `Clock::get` is opaque (gap C6), so
   every theorem takes the clock value as a hypothesis. The Anchor account constraint
   `epoch_state.carnage_pending` (expire_carnage.rs, accounts struct) is not part of the handler
   body and is not modelled; it only narrows when the handler can run. -/
import FffCarnage.Funs
import FffProofs.CarnageCap
open Aeneas Aeneas.Std Result fff_carnage

namespace FffProofs.Carnage

abbrev ES := state.epoch_state.EpochState
abbrev ExpCtx := anchor_lang.Context instructions.expire_carnage.ExpireCarnage
  instructions.expire_carnage.ExpireCarnageBumps

/-- The epoch state after a successful expiry: pending cleared, action None (0), generation,
    deadline and lock zeroed; every other field unchanged. -/
def expired (es : ES) : ES :=
  { es with carnage_pending := false, carnage_action := 0#u8, carnage_generation := 0#u32,
            carnage_deadline_slot := 0#u64, carnage_lock_slot := 0#u64 }

/-- The precise success condition of `expire_carnage`. -/
def ExpireOK (es : ES) (g : U32) (slot : U64) : Prop :=
  g = es.current_epoch ∧ g = es.carnage_generation ∧ es.carnage_deadline_slot.val < slot.val

/-- **Live code.** If the generation matches the current epoch and the pending trigger, and the
    clock is past the deadline, `expire_carnage` succeeds and writes exactly `expired`; the
    Carnage fund state and the SOL vault are untouched (expiry moves no SOL). -/
theorem expire_ok (ctx : ExpCtx) (g : U32) (clk : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok clk))
    (h : ExpireOK ctx.accounts.epoch_state.data g clk.slot) :
    instructions.expire_carnage.handler ctx g =
      ok (.Ok (), { ctx with accounts := { ctx.accounts with
        epoch_state := { ctx.accounts.epoch_state with
          data := expired ctx.accounts.epoch_state.data } } }) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h3' : clk.slot > ctx.accounts.epoch_state.data.carnage_deadline_slot := h3
  unfold instructions.expire_carnage.handler
  simp only [hclk, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    anchor_lang.Account.Insts.CoreOpsDerefDeref.deref, ← h1, ← h2, ↓reduceIte, h3',
    anchor_lang.AccountInfoData.impl.lamports, anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut,
    state.enums.CarnageAction.to_u8]
  simp [expired]
  rfl

/-- **Live code.** In every other case `expire_carnage` returns an error and leaves all
    accounts as they were. -/
theorem expire_err (ctx : ExpCtx) (g : U32) (clk : anchor_lang.Clock)
    (hclk : anchor_lang.Clock.get = ok (.Ok clk))
    (h : ¬ ExpireOK ctx.accounts.epoch_state.data g clk.slot) :
    ∃ e, instructions.expire_carnage.handler ctx g = ok (.Err e, ctx) := by
  unfold ExpireOK at h
  unfold instructions.expire_carnage.handler
  simp only [hclk, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    anchor_lang.Account.Insts.CoreOpsDerefDeref.deref,
    anchor_lang.error.Error.Insts.CoreConvertFromEpochError.from]
  by_cases h1 : g = ctx.accounts.epoch_state.data.current_epoch
  · by_cases h2 : g = ctx.accounts.epoch_state.data.carnage_generation
    · have h3 : ¬ clk.slot > ctx.accounts.epoch_state.data.carnage_deadline_slot := by
        intro h3; exact h ⟨h1, h2, h3⟩
      rw [if_pos h1, if_pos h2, if_neg h3]; simp
    · rw [if_pos h1, if_neg h2]; simp
  · rw [if_neg h1]; simp

/-- Consequence for target 50: after a successful expiry nothing is pending, so a later
    `execute_carnage*` (which requires `carnage_pending`, a matching generation and a non-zero
    generation context) has nothing to run; and the generation is reset to 0. -/
theorem expire_clears_pending (es : ES) :
    (expired es).carnage_pending = false ∧ (expired es).carnage_generation = 0#u32 ∧
    (expired es).carnage_deadline_slot = 0#u64 := ⟨rfl, rfl, rfl⟩

/-- Non-vacuity: the success condition is satisfiable (generation 7 = current epoch = pending
    generation, deadline 1000, clock slot 1001). -/
theorem expire_witness (es : ES) (h1 : es.current_epoch = 7#u32) (h2 : es.carnage_generation = 7#u32)
    (h3 : es.carnage_deadline_slot = 1000#u64) : ExpireOK es 7#u32 1001#u64 := by
  refine ⟨h1.symm, h2.symm, ?_⟩; rw [h3]; decide

end FffProofs.Carnage
