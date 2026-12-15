//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! conversion-vault program at the pinned commit (see pins.toml / scripts/check-source.sh). The
//! live lib.rs (entrypoint, security.txt, the `#[program]` dispatch) is replaced by this file.
use anchor_lang::prelude::*;
pub mod constants;
pub mod error;
pub mod helpers;
pub mod instructions;
pub mod state;

/// As the live `declare_id!` (mainnet build).
pub const ID: Pubkey = pubkey!("5uawA6ehYTu69Ggvm3LSK84qFawPKxbWgfngwj15NRJ");

/// As Anchor's generated `program` module (only named as an account type in `Initialize`).
pub mod program {
    pub struct ConversionVault;
}
