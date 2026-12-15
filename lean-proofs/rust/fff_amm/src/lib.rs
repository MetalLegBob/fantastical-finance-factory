//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! AMM program at the pinned commit (see pins.toml / scripts/check-source.sh), except
//! `instructions/mod.rs` (wiring: only the four pool handlers; the admin instructions never touch
//! a pool).
pub mod constants;
pub mod errors;
pub mod events;
pub mod helpers;
pub mod instructions;
pub mod state;
