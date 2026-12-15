//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! staking program at the pinned commit (see pins.toml / scripts/check-source.sh).
pub mod constants;
pub mod errors;
pub mod events;
pub mod helpers;
pub mod instructions;
pub mod state;

/// Stand-in for the `program` module Anchor's `#[program]` macro generates (the program's marker
/// type, named by `initialize_stake_pool`'s `Program<'info, crate::program::Staking>`).
pub mod program {
    pub struct Staking;
}
