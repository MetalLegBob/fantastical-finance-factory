//! STAND-IN for `orao_solana_vrf::ID_CONST`: ORAO's public mainnet program ID. Only read by the
//! epoch constants' compile-time ID check, never by the maths.
pub const ID_CONST: anchor_lang::Pubkey =
    anchor_lang::pubkey!("VRFzZoJdhFWL8rkvu87LpKM3RbcVezpMEc6X5GVDr7y");

// ---------------------------------------------------------------------------------------------
// Epoch state-machine crate only (feature `epoch_sm`). STAND-INS for the ORAO items that
// `trigger_epoch_transition`, `retry_epoch_vrf` and `consume_randomness` name. Every function
// here is foreign to the model, so OPAQUE: theorems hold for whatever these return. Listed as
// gaps E-ORAO* in docs/batch-epoch.md.
#[cfg(feature = "epoch_sm")]
pub use epoch_sm::*;

#[cfg(feature = "epoch_sm")]
mod epoch_sm {
    use anchor_lang::{AccountInfo, CpiContext, Pubkey, Result};

    /// ORAO's network-configuration seed (only named by an account constraint, outside the model).
    pub const CONFIG_ACCOUNT_SEED: &[u8] = b"orao-vrf-network-configuration";

    pub mod program {
        /// Marker type of the ORAO VRF program (`Program<'info, OraoVrf>`).
        pub struct OraoVrf;
    }

    pub mod state {
        /// ORAO's network state account (nothing is read from it by the copied code).
        pub struct NetworkState {
            pub _unused: u8,
        }

        /// Layout version of a randomness request account.
        #[derive(Clone, Copy, PartialEq, Eq)]
        pub enum RandomnessAccountVersion {
            V1,
            V2,
        }

        /// A randomness request account, as `consume_randomness` reads it.
        pub struct RandomnessAccountData {
            pub version: RandomnessAccountVersion,
            pub seed: [u8; 32],
            pub randomness: Option<[u8; 64]>,
        }

        impl RandomnessAccountData {
            /// As `AccountDeserialize::try_deserialize`. OPAQUE (any value or an error).
            pub fn try_deserialize(buf: &mut &[u8]) -> anchor_lang::Result<Self> {
                let _ = buf;
                Err(anchor_lang::error::Error)
            }
            /// The account's layout version. OPAQUE.
            pub fn version(&self) -> RandomnessAccountVersion {
                self.version
            }
            /// The request seed the account was created for. OPAQUE.
            pub fn seed(&self) -> &[u8; 32] {
                &self.seed
            }
            /// The 64 fulfilled bytes, once the oracle has revealed them. OPAQUE.
            pub fn fulfilled_randomness(&self) -> Option<&[u8; 64]> {
                self.randomness.as_ref()
            }
        }
    }

    /// As `orao_solana_vrf::randomness_account_address`: the request PDA for a seed. OPAQUE.
    pub fn randomness_account_address(program_id: &Pubkey, seed: &[u8; 32]) -> Pubkey {
        let _ = (program_id, seed);
        Pubkey([0; 32])
    }

    pub mod cpi {
        pub mod accounts {
            use anchor_lang::AccountInfo;
            /// Accounts of ORAO's `request_v2` instruction.
            pub struct RequestV2 {
                pub payer: AccountInfo<'static>,
                pub network_state: AccountInfo<'static>,
                pub treasury: AccountInfo<'static>,
                pub request: AccountInfo<'static>,
                pub system_program: AccountInfo<'static>,
            }
        }
        /// As `orao_solana_vrf::cpi::request_v2`: the CPI that opens a randomness request. OPAQUE
        /// (it may fail; it changes nothing the epoch model tracks).
        pub fn request_v2<'a, 'b, 'c, 'info>(
            ctx: super::CpiContext<'a, 'b, 'c, 'info, accounts::RequestV2>,
            seed: [u8; 32],
        ) -> super::Result<()> {
            let _ = (ctx, seed);
            Ok(())
        }
    }
    #[allow(unused_imports)]
    use AccountInfo as _AccountInfoUsed;
}
