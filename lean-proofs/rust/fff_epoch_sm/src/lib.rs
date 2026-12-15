//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! epoch program at the pinned commit (pins.toml / scripts/check-source.sh). This crate holds the
//! epoch STATE MACHINE handlers (initialize_epoch_state, activate_epoch_safety,
//! trigger_epoch_transition, consume_randomness, retry_epoch_vrf, terminal_vrf_fallback, the
//! ArbConfig instructions and the trading-pause instructions). The Carnage handlers
//! (execute_carnage*, expire_carnage, initialize_carnage_fund, carnage_execution.rs) are not
//! included; the module lists below name only the copied files.
pub mod constants;
pub mod errors;
pub mod events;
pub mod helpers {
    pub mod carnage;
    pub mod staking;
    pub mod tax_derivation;
    pub mod vrf;

    pub use carnage::*;
    pub use staking::*;
    pub use tax_derivation::*;
    pub use vrf::*;
}
pub mod instructions {
    pub mod accept_arb_config_authority;
    pub mod activate_epoch_safety;
    pub mod clear_trading_pause;
    pub mod consume_randomness;
    pub mod initialize_arb_config;
    pub mod initialize_epoch_state;
    pub mod retry_epoch_vrf;
    pub mod set_trading_pause;
    pub mod terminal_vrf_fallback;
    pub mod trigger_epoch_transition;
    pub mod update_arb_config;

    pub use accept_arb_config_authority::*;
    pub use activate_epoch_safety::*;
    pub use clear_trading_pause::*;
    pub use consume_randomness::*;
    pub use initialize_arb_config::*;
    pub use initialize_epoch_state::*;
    pub use retry_epoch_vrf::*;
    pub use set_trading_pause::*;
    pub use terminal_vrf_fallback::*;
    pub use trigger_epoch_transition::*;
    pub use update_arb_config::*;
}
pub mod state {
    pub mod arb_config;
    pub mod carnage_fund_state;
    pub mod enums;
    pub mod epoch_state;

    pub use arb_config::*;
    pub use carnage_fund_state::*;
    pub use enums::*;
    pub use epoch_state::*;
}

/// Stand-in for the `program` module Anchor's `#[program]` macro generates (the program's marker
/// type, named by `Program<'info, crate::program::EpochProgram>` in the init account structs).
pub mod program {
    pub struct EpochProgram;
}
