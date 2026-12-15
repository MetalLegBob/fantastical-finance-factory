//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! vote program at the pinned commit (see pins.toml / scripts/check-source.sh). The live `lib.rs`
//! holds only the security.txt, the release-identity static, `declare_id!` and the `#[program]`
//! dispatch to the three handlers; the program id is reproduced here as `ID`.
use anchor_lang::prelude::*;

pub mod constants;
pub mod errors;
pub mod events;
pub mod instructions;
pub mod state;

/// As the live `declare_id!("8xeFnfKe6CrzS2MZoP9qVhRCAR1KX8isDpLNuurP9Lsd")` (mainnet arm).
pub const ID: Pubkey = pubkey!("8xeFnfKe6CrzS2MZoP9qVhRCAR1KX8isDpLNuurP9Lsd");
