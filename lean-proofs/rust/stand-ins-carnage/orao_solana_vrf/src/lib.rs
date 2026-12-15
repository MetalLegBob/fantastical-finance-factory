//! STAND-IN for `orao_solana_vrf::ID_CONST`: ORAO's public mainnet program ID. Only read by the
//! epoch constants' compile-time ID check, never by the maths.
pub const ID_CONST: anchor_lang::Pubkey =
    anchor_lang::pubkey!("VRFzZoJdhFWL8rkvu87LpKM3RbcVezpMEc6X5GVDr7y");
