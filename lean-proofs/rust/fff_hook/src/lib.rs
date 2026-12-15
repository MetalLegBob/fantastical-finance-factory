//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! transfer-hook program at the pinned commit (see pins.toml / scripts/check-source.sh), except
//! `instructions/mod.rs` (wiring: every instruction except `initialize_extra_account_meta_list`,
//! which writes only the per-mint extra-account-meta PDA and is checked by reading).
use anchor_lang::prelude::*;
pub mod errors;
pub mod events;
pub mod instructions;
pub mod state;

/// As the live `declare_id!` (mainnet build).
pub const ID: Pubkey = pubkey!("CiQPQrmQh6BPhb9k7dFnsEs5gKPgdrvNKFc5xie5xVGd");

/// As Anchor's generated `program` module (only named as an account type).
pub mod program {
    pub struct TransferHook;
}
