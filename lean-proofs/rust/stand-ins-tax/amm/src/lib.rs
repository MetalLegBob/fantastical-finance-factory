//! STAND-IN for the parts of the AMM crate that the copied Tax files name (hand-written).
//! Foreign to the Tax model, so every function here is OPAQUE to the proofs (gaps X*,
//! docs/batch-tax.md). The AMM itself is modelled separately (lean/FffAmm).
pub mod helpers {
    pub mod mint_policy {
        /// As the live `MintPolicyViolation`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum MintPolicyViolation {
            UnsupportedMintOwner,
            InvalidMintData,
            NonZeroTransferFee,
        }
        /// As the live `validate_amount_preserving_mint` (amm/helpers/mint_policy.rs). OPAQUE.
        pub fn validate_amount_preserving_mint(
            _mint_info: &anchor_lang::AccountInfo<'_>,
        ) -> core::result::Result<(), MintPolicyViolation> {
            Ok(())
        }
    }
}
pub mod state {
    /// Stand-in for the AMM `PoolState` type: only its account discriminator is named by Tax.
    pub struct PoolState;
    impl anchor_lang::Discriminator for PoolState {
        const DISCRIMINATOR: &'static [u8] = &[0; 8];
    }
}
