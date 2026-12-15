//! Wiring only (hand-written). Every other file in this crate except `helpers/mod.rs`,
//! `helpers/split_standin.rs` and `instructions/mod.rs` is a byte-identical copy of the live Tax
//! program at the pinned commit (see pins.toml / scripts/check-source.sh).
pub mod constants;
pub mod errors;
pub mod events;
pub mod helpers;
pub mod instructions;
pub mod state;

/// As the Tax program's `declare_id!`.
pub const ID: anchor_lang::Pubkey = anchor_lang::pubkey!("43fZGRtmEsP7ExnJE1dbTbNjaP1ncvVmMPusSeksWGEj");
