/- Target 100 (batch layout), part 2: the struct mirrors agree byte for byte.

   For each account read across programs, the OWNER's struct (the program that writes it) and each
   MIRROR (a reader's copy) are taken from the machine translations of the pinned Rust (Aeneas),
   and each gets its Borsh encoder, generated from its own translated declaration (its fields in
   its declaration order, each encoded by its translated type). `toX` maps owner fields to mirror
   fields by NAME. The agreement theorems say the mirror's bytes of "the owner's value, by name"
   are exactly the owner's bytes: same order, same types, same widths. If a mirror had two fields
   swapped, a width changed, a field missing or added, these would fail (see the mutation log).
   With the injectivity theorems: the only mirror value whose bytes are the owner's bytes is
   `toX s`, so (under ASSUMPTION BORSH, LayoutBytes.lean) the mirror decodes the owner's account
   to the same field values.

   Rust (09fa2c6fc): epoch-program/src/state/epoch_state.rs (owner) vs
   tax-program/src/state/epoch_state_reader.rs:19-73; epoch-program/src/state/arb_config.rs (owner)
   vs amm/src/state/arb_config_reader.rs and tax-program/src/state/arb_config_reader.rs. -/
import FffProofs.LayoutBytes
import FffEpochSm.Types
import FffCarnage.Funs
import FffTax.Types
import FffAmm.Types
import FffLayoutTax.Types
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace FffProofs.Layout

/-! ## EpochState (164 bytes of data) -/

/-- Owner: Epoch program `EpochState` (fff_epoch_sm). -/
def encEpochOwner (s : fff_epoch_sm.state.epoch_state.EpochState) : Bytes :=
    eU64 s.genesis_slot ++
    eU32 s.current_epoch ++
    eU64 s.epoch_start_slot ++
    eU8 s.cheap_side ++
    eU16 s.low_tax_bps ++
    eU16 s.high_tax_bps ++
    eU16 s.crime_buy_tax_bps ++
    eU16 s.crime_sell_tax_bps ++
    eU16 s.fraud_buy_tax_bps ++
    eU16 s.fraud_sell_tax_bps ++
    eU64 s.vrf_request_slot ++
    eBool s.vrf_pending ++
    eBool s.taxes_confirmed ++
    eArr s.pending_randomness_account ++
    eBool s.carnage_pending ++
    eU8 s.carnage_target ++
    eU8 s.carnage_action ++
    eU64 s.carnage_deadline_slot ++
    eU64 s.carnage_lock_slot ++
    eU32 s.last_carnage_epoch ++
    eU64 s.pause_end_slot ++
    eBool s.trading_paused ++
    eU8 s.safety_version ++
    eU64 s.vrf_transition_start_slot ++
    eU64 s.pending_seed_slot ++
    eU8 s.vrf_attempts ++
    eU32 s.carnage_generation ++
    eU32 s.last_degraded_epoch ++
    eU8 s.last_vrf_fallback_reason ++
    eArr s.reserved ++
    eBool s.initialized ++
    eU8 s.bump

/-- Mirror: Tax `epoch_state_reader::EpochState`. -/
def encEpochTax (s : fff_tax.state.epoch_state_reader.EpochState) : Bytes :=
    eU64 s.genesis_slot ++
    eU32 s.current_epoch ++
    eU64 s.epoch_start_slot ++
    eU8 s.cheap_side ++
    eU16 s.low_tax_bps ++
    eU16 s.high_tax_bps ++
    eU16 s.crime_buy_tax_bps ++
    eU16 s.crime_sell_tax_bps ++
    eU16 s.fraud_buy_tax_bps ++
    eU16 s.fraud_sell_tax_bps ++
    eU64 s.vrf_request_slot ++
    eBool s.vrf_pending ++
    eBool s.taxes_confirmed ++
    eArr s.pending_randomness_account ++
    eBool s.carnage_pending ++
    eU8 s.carnage_target ++
    eU8 s.carnage_action ++
    eU64 s.carnage_deadline_slot ++
    eU64 s.carnage_lock_slot ++
    eU32 s.last_carnage_epoch ++
    eU64 s.pause_end_slot ++
    eBool s.trading_paused ++
    eU8 s.safety_version ++
    eU64 s.vrf_transition_start_slot ++
    eU64 s.pending_seed_slot ++
    eU8 s.vrf_attempts ++
    eU32 s.carnage_generation ++
    eU32 s.last_degraded_epoch ++
    eU8 s.last_vrf_fallback_reason ++
    eArr s.reserved ++
    eBool s.initialized ++
    eU8 s.bump

/-- Copy in the Carnage model (same pinned source file as the owner). -/
def encEpochCarnage (s : fff_carnage.state.epoch_state.EpochState) : Bytes :=
    eU64 s.genesis_slot ++
    eU32 s.current_epoch ++
    eU64 s.epoch_start_slot ++
    eU8 s.cheap_side ++
    eU16 s.low_tax_bps ++
    eU16 s.high_tax_bps ++
    eU16 s.crime_buy_tax_bps ++
    eU16 s.crime_sell_tax_bps ++
    eU16 s.fraud_buy_tax_bps ++
    eU16 s.fraud_sell_tax_bps ++
    eU64 s.vrf_request_slot ++
    eBool s.vrf_pending ++
    eBool s.taxes_confirmed ++
    eArr s.pending_randomness_account ++
    eBool s.carnage_pending ++
    eU8 s.carnage_target ++
    eU8 s.carnage_action ++
    eU64 s.carnage_deadline_slot ++
    eU64 s.carnage_lock_slot ++
    eU32 s.last_carnage_epoch ++
    eU64 s.pause_end_slot ++
    eBool s.trading_paused ++
    eU8 s.safety_version ++
    eU64 s.vrf_transition_start_slot ++
    eU64 s.pending_seed_slot ++
    eU8 s.vrf_attempts ++
    eU32 s.carnage_generation ++
    eU32 s.last_degraded_epoch ++
    eU8 s.last_vrf_fallback_reason ++
    eArr s.reserved ++
    eBool s.initialized ++
    eU8 s.bump

/-- The owner's value seen through the mirror: each mirror field takes the owner field OF THE SAME NAME. -/
def toEpochTax (s : fff_epoch_sm.state.epoch_state.EpochState) : fff_tax.state.epoch_state_reader.EpochState :=
  {
    genesis_slot := s.genesis_slot,
    current_epoch := s.current_epoch,
    epoch_start_slot := s.epoch_start_slot,
    cheap_side := s.cheap_side,
    low_tax_bps := s.low_tax_bps,
    high_tax_bps := s.high_tax_bps,
    crime_buy_tax_bps := s.crime_buy_tax_bps,
    crime_sell_tax_bps := s.crime_sell_tax_bps,
    fraud_buy_tax_bps := s.fraud_buy_tax_bps,
    fraud_sell_tax_bps := s.fraud_sell_tax_bps,
    vrf_request_slot := s.vrf_request_slot,
    vrf_pending := s.vrf_pending,
    taxes_confirmed := s.taxes_confirmed,
    pending_randomness_account := s.pending_randomness_account,
    carnage_pending := s.carnage_pending,
    carnage_target := s.carnage_target,
    carnage_action := s.carnage_action,
    carnage_deadline_slot := s.carnage_deadline_slot,
    carnage_lock_slot := s.carnage_lock_slot,
    last_carnage_epoch := s.last_carnage_epoch,
    pause_end_slot := s.pause_end_slot,
    trading_paused := s.trading_paused,
    safety_version := s.safety_version,
    vrf_transition_start_slot := s.vrf_transition_start_slot,
    pending_seed_slot := s.pending_seed_slot,
    vrf_attempts := s.vrf_attempts,
    carnage_generation := s.carnage_generation,
    last_degraded_epoch := s.last_degraded_epoch,
    last_vrf_fallback_reason := s.last_vrf_fallback_reason,
    reserved := s.reserved,
    initialized := s.initialized,
    bump := s.bump
  }

/-- The owner's value seen through the mirror: each mirror field takes the owner field OF THE SAME NAME. -/
def toEpochCarnage (s : fff_epoch_sm.state.epoch_state.EpochState) : fff_carnage.state.epoch_state.EpochState :=
  {
    genesis_slot := s.genesis_slot,
    current_epoch := s.current_epoch,
    epoch_start_slot := s.epoch_start_slot,
    cheap_side := s.cheap_side,
    low_tax_bps := s.low_tax_bps,
    high_tax_bps := s.high_tax_bps,
    crime_buy_tax_bps := s.crime_buy_tax_bps,
    crime_sell_tax_bps := s.crime_sell_tax_bps,
    fraud_buy_tax_bps := s.fraud_buy_tax_bps,
    fraud_sell_tax_bps := s.fraud_sell_tax_bps,
    vrf_request_slot := s.vrf_request_slot,
    vrf_pending := s.vrf_pending,
    taxes_confirmed := s.taxes_confirmed,
    pending_randomness_account := s.pending_randomness_account,
    carnage_pending := s.carnage_pending,
    carnage_target := s.carnage_target,
    carnage_action := s.carnage_action,
    carnage_deadline_slot := s.carnage_deadline_slot,
    carnage_lock_slot := s.carnage_lock_slot,
    last_carnage_epoch := s.last_carnage_epoch,
    pause_end_slot := s.pause_end_slot,
    trading_paused := s.trading_paused,
    safety_version := s.safety_version,
    vrf_transition_start_slot := s.vrf_transition_start_slot,
    pending_seed_slot := s.pending_seed_slot,
    vrf_attempts := s.vrf_attempts,
    carnage_generation := s.carnage_generation,
    last_degraded_epoch := s.last_degraded_epoch,
    last_vrf_fallback_reason := s.last_vrf_fallback_reason,
    reserved := s.reserved,
    initialized := s.initialized,
    bump := s.bump
  }

/-! ## ArbConfig (273 bytes of data) -/

/-- Owner: Epoch program `ArbConfig`. -/
def encArbOwner (s : fff_epoch_sm.state.arb_config.ArbConfig) : Bytes :=
    eArr s.authority ++
    eArr s.pending_authority ++
    eArr s.wallet_a ++
    eArr s.wallet_b ++
    eArr s.pause_authority ++
    eArr s.pause_tripwire ++
    eU64 s.pause_slots ++
    eU64 s.epoch_length_slots ++
    eU8 s.bump ++
    eArr s.reserved

/-- Mirror: AMM `arb_config_reader::ArbConfig`. -/
def encArbAmm (s : fff_amm.state.arb_config_reader.ArbConfig) : Bytes :=
    eArr s.authority ++
    eArr s.pending_authority ++
    eArr s.wallet_a ++
    eArr s.wallet_b ++
    eArr s.pause_authority ++
    eArr s.pause_tripwire ++
    eU64 s.pause_slots ++
    eU64 s.epoch_length_slots ++
    eU8 s.bump ++
    eArr s.reserved

/-- Mirror: Tax `arb_config_reader::ArbConfig`. -/
def encArbTax (s : fff_layout_tax.state.arb_config_reader.ArbConfig) : Bytes :=
    eArr s.authority ++
    eArr s.pending_authority ++
    eArr s.wallet_a ++
    eArr s.wallet_b ++
    eArr s.pause_authority ++
    eArr s.pause_tripwire ++
    eU64 s.pause_slots ++
    eU64 s.epoch_length_slots ++
    eU8 s.bump ++
    eArr s.reserved

/-- Copy in the Carnage model (same pinned source file as the owner). -/
def encArbCarnage (s : fff_carnage.state.arb_config.ArbConfig) : Bytes :=
    eArr s.authority ++
    eArr s.pending_authority ++
    eArr s.wallet_a ++
    eArr s.wallet_b ++
    eArr s.pause_authority ++
    eArr s.pause_tripwire ++
    eU64 s.pause_slots ++
    eU64 s.epoch_length_slots ++
    eU8 s.bump ++
    eArr s.reserved

/-- The owner's value seen through the mirror: each mirror field takes the owner field OF THE SAME NAME. -/
def toArbAmm (s : fff_epoch_sm.state.arb_config.ArbConfig) : fff_amm.state.arb_config_reader.ArbConfig :=
  {
    authority := s.authority,
    pending_authority := s.pending_authority,
    wallet_a := s.wallet_a,
    wallet_b := s.wallet_b,
    pause_authority := s.pause_authority,
    pause_tripwire := s.pause_tripwire,
    pause_slots := s.pause_slots,
    epoch_length_slots := s.epoch_length_slots,
    bump := s.bump,
    reserved := s.reserved
  }

/-- The owner's value seen through the mirror: each mirror field takes the owner field OF THE SAME NAME. -/
def toArbTax (s : fff_epoch_sm.state.arb_config.ArbConfig) : fff_layout_tax.state.arb_config_reader.ArbConfig :=
  {
    authority := s.authority,
    pending_authority := s.pending_authority,
    wallet_a := s.wallet_a,
    wallet_b := s.wallet_b,
    pause_authority := s.pause_authority,
    pause_tripwire := s.pause_tripwire,
    pause_slots := s.pause_slots,
    epoch_length_slots := s.epoch_length_slots,
    bump := s.bump,
    reserved := s.reserved
  }

/-- The owner's value seen through the mirror: each mirror field takes the owner field OF THE SAME NAME. -/
def toArbCarnage (s : fff_epoch_sm.state.arb_config.ArbConfig) : fff_carnage.state.arb_config.ArbConfig :=
  {
    authority := s.authority,
    pending_authority := s.pending_authority,
    wallet_a := s.wallet_a,
    wallet_b := s.wallet_b,
    pause_authority := s.pause_authority,
    pause_tripwire := s.pause_tripwire,
    pause_slots := s.pause_slots,
    epoch_length_slots := s.epoch_length_slots,
    bump := s.bump,
    reserved := s.reserved
  }

/-! ## EpochState: sizes, agreement, unique decoding -/

/-- The owner's data is 164 bytes (Rust: `EpochState::DATA_LEN == 164`, const-asserted). -/
theorem epoch_owner_len (s : fff_epoch_sm.state.epoch_state.EpochState) :
    (encEpochOwner s).length = 164 := by
  unfold encEpochOwner; layout_len

theorem epoch_tax_len (m : fff_tax.state.epoch_state_reader.EpochState) :
    (encEpochTax m).length = 164 := by
  unfold encEpochTax; layout_len

/-- **Tax's EpochState mirror agrees with the Epoch program's EpochState, byte for byte.** -/
theorem epoch_tax_agrees (s : fff_epoch_sm.state.epoch_state.EpochState) :
    encEpochTax (toEpochTax s) = encEpochOwner s := rfl

theorem epoch_tax_inj (m₁ m₂ : fff_tax.state.epoch_state_reader.EpochState)
    (h : encEpochTax m₁ = encEpochTax m₂) : m₁ = m₂ := by
  unfold encEpochTax at h; layout_inj h
  cases m₁; cases m₂; dsimp only at *; subst_vars; rfl

/-- **Tax reads exactly the Epoch program's field values**: the only Tax-mirror value whose bytes
    are the owner's bytes is the owner's value, field by field by name. -/
theorem epoch_tax_decodes (s : fff_epoch_sm.state.epoch_state.EpochState)
    (m : fff_tax.state.epoch_state_reader.EpochState) (h : encEpochTax m = encEpochOwner s) :
    m = toEpochTax s :=
  epoch_tax_inj _ _ (h.trans (epoch_tax_agrees s).symm)

theorem epoch_carnage_agrees (s : fff_epoch_sm.state.epoch_state.EpochState) :
    encEpochCarnage (toEpochCarnage s) = encEpochOwner s := rfl

/-! ## ArbConfig: sizes, agreement (AMM and Tax readers), unique decoding -/

/-- The owner's data is 273 bytes (Rust: `ArbConfig::DATA_LEN == 273`, const-asserted). -/
theorem arb_owner_len (s : fff_epoch_sm.state.arb_config.ArbConfig) :
    (encArbOwner s).length = 273 := by
  unfold encArbOwner; layout_len

/-- The translated `ArbConfig::DATA_LEN` (`6 * 32 + 8 + 8 + 1 + 64`) evaluates to 273 without
    overflow: the constant the Epoch program sizes the account with is the encoding's length. -/
theorem arb_data_len_const :
    fff_carnage.state.arb_config.ArbConfig.DATA_LEN ⦃ n => n.val = 273 ⦄ := by
  unfold fff_carnage.state.arb_config.ArbConfig.DATA_LEN
  step*

theorem arb_amm_agrees (s : fff_epoch_sm.state.arb_config.ArbConfig) :
    encArbAmm (toArbAmm s) = encArbOwner s := rfl

theorem arb_tax_agrees (s : fff_epoch_sm.state.arb_config.ArbConfig) :
    encArbTax (toArbTax s) = encArbOwner s := rfl

theorem arb_carnage_agrees (s : fff_epoch_sm.state.arb_config.ArbConfig) :
    encArbCarnage (toArbCarnage s) = encArbOwner s := rfl

theorem arb_amm_inj (m₁ m₂ : fff_amm.state.arb_config_reader.ArbConfig)
    (h : encArbAmm m₁ = encArbAmm m₂) : m₁ = m₂ := by
  unfold encArbAmm at h; layout_inj h
  cases m₁; cases m₂; dsimp only at *; subst_vars; rfl

theorem arb_tax_inj (m₁ m₂ : fff_layout_tax.state.arb_config_reader.ArbConfig)
    (h : encArbTax m₁ = encArbTax m₂) : m₁ = m₂ := by
  unfold encArbTax at h; layout_inj h
  cases m₁; cases m₂; dsimp only at *; subst_vars; rfl

/-- **The AMM reads exactly the Epoch program's ArbConfig.** -/
theorem arb_amm_decodes (s : fff_epoch_sm.state.arb_config.ArbConfig)
    (m : fff_amm.state.arb_config_reader.ArbConfig) (h : encArbAmm m = encArbOwner s) :
    m = toArbAmm s :=
  arb_amm_inj _ _ (h.trans (arb_amm_agrees s).symm)

/-- **Tax reads exactly the Epoch program's ArbConfig.** -/
theorem arb_tax_decodes (s : fff_epoch_sm.state.arb_config.ArbConfig)
    (m : fff_layout_tax.state.arb_config_reader.ArbConfig) (h : encArbTax m = encArbOwner s) :
    m = toArbTax s :=
  arb_tax_inj _ _ (h.trans (arb_tax_agrees s).symm)

/-- Non-vacuity of the decoding theorems: their hypothesis is met (by the owner's value, by name). -/
theorem mirrors_decode_nonvacuous (e : fff_epoch_sm.state.epoch_state.EpochState)
    (a : fff_epoch_sm.state.arb_config.ArbConfig) :
    (∃ m, encEpochTax m = encEpochOwner e) ∧ (∃ m, encArbAmm m = encArbOwner a) ∧
      (∃ m, encArbTax m = encArbOwner a) :=
  ⟨⟨_, epoch_tax_agrees e⟩, ⟨_, arb_amm_agrees a⟩, ⟨_, arb_tax_agrees a⟩⟩

end FffProofs.Layout
