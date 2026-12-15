//! STAND-IN for the parts of `spl_token_2022` the copied transfer-hook files name (hand-written).
//! Only reached through `check_is_transferring`, which the model treats as opaque (gap H2,
//! docs/batch-vaulthook.md). Function bodies here are NOT used by the proofs.

/// The Token-2022 program id.
pub fn id() -> anchor_lang::Pubkey {
    anchor_lang::pubkey!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb")
}

pub mod pod {
    /// Stand-in for the zero-copy token account layout.
    pub struct PodAccount;
}

pub mod extension {
    pub struct ProgramError;
    /// Stand-in for the zero-copy account-with-extensions view.
    pub struct PodStateWithExtensions<'data, S> {
        pub base: &'data S,
        pub tlv_data: &'data [u8],
    }
    impl<'data, S> PodStateWithExtensions<'data, S> {
        pub fn unpack(_input: &'data [u8]) -> Result<Self, ProgramError> {
            Err(ProgramError)
        }
    }
    pub trait BaseStateWithExtensions<S> {
        fn get_extension<V>(&self) -> Result<&V, ProgramError>;
    }
    impl<'data, S> BaseStateWithExtensions<S> for PodStateWithExtensions<'data, S> {
        fn get_extension<V>(&self) -> Result<&V, ProgramError> {
            Err(ProgramError)
        }
    }
    pub mod transfer_hook {
        /// Stand-in for `PodBool`.
        #[derive(Clone, Copy)]
        pub struct PodBool(pub u8);
        impl From<PodBool> for bool {
            fn from(b: PodBool) -> bool {
                b.0 != 0
            }
        }
        /// The per-account `TransferHookAccount` extension: `transferring` is set by Token-2022
        /// only while it executes a transfer of this account.
        pub struct TransferHookAccount {
            pub transferring: PodBool,
        }
    }
}
