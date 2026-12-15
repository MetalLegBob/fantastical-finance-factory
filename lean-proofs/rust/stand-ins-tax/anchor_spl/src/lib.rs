//! STAND-IN for the parts of `anchor_spl` that the copied staking files name (hand-written).
//! Each item is listed in docs/gap-report.md. Function bodies here are NOT used by the proofs.

pub mod token_interface {
    use anchor_lang::Pubkey;
    /// Stand-in for a Token / Token-2022 mint account (deserialised).
    pub struct Mint {
        pub decimals: u8,
    }
    /// Stand-in for a Token / Token-2022 token account (deserialised).
    pub struct TokenAccount {
        pub mint: Pubkey,
        pub owner: Pubkey,
        pub amount: u64,
    }
    /// Stand-in for the Token / Token-2022 program marker type.
    pub struct TokenInterface;

    /// AMM crate: `InterfaceAccount<'info, Mint>`: the mint's fields plus its `AccountInfo`.
    #[cfg(feature = "amm")]
    pub struct MintAccount {
        pub decimals: u8,
        pub info: anchor_lang::AccountInfoData,
    }
    /// AMM crate: `InterfaceAccount<'info, TokenAccount>`: the token account's fields plus its
    /// `AccountInfo`.
    #[cfg(feature = "amm")]
    pub struct TokenAccountAccount {
        pub mint: Pubkey,
        pub owner: Pubkey,
        pub amount: u64,
        pub info: anchor_lang::AccountInfoData,
    }
    #[cfg(feature = "amm")]
    impl anchor_lang::InterfaceAccountType for Mint {
        type Acc = MintAccount;
    }
    #[cfg(feature = "amm")]
    impl anchor_lang::InterfaceAccountType for TokenAccount {
        type Acc = TokenAccountAccount;
    }
    #[cfg(feature = "amm")]
    impl MintAccount {
        /// As `ToAccountInfo::to_account_info`.
        pub fn to_account_info(&self) -> anchor_lang::AccountInfoData {
            self.info.clone()
        }
        /// As Anchor's `Key::key`.
        pub fn key(&self) -> Pubkey {
            *self.info.key
        }
    }
    #[cfg(feature = "amm")]
    impl TokenAccountAccount {
        /// As `ToAccountInfo::to_account_info`.
        pub fn to_account_info(&self) -> anchor_lang::AccountInfoData {
            self.info.clone()
        }
        /// As Anchor's `Key::key`.
        pub fn key(&self) -> Pubkey {
            *self.info.key
        }
        /// TAX crate: as `InterfaceAccount::reload` (re-reads the account after a CPI). OPAQUE
        /// to the proofs: theorems hold for any re-read value (gap X4).
        pub fn reload(&mut self) -> anchor_lang::Result<()> {
            Ok(())
        }
    }

    /// Stand-in for the `TransferChecked` CPI accounts (AMM crate; only built inside the opaque
    /// SPL transfer helper).
    #[cfg(feature = "amm")]
    pub struct TransferChecked {
        pub from: anchor_lang::AccountInfoData,
        pub mint: anchor_lang::AccountInfoData,
        pub to: anchor_lang::AccountInfoData,
        pub authority: anchor_lang::AccountInfoData,
    }
    /// Stand-in for `token_interface::transfer_checked` (the CPI; moves nothing here). Only
    /// reached through the opaque SPL transfer helper.
    #[cfg(feature = "amm")]
    pub fn transfer_checked<'a, 'b, 'c, 'info>(
        _ctx: anchor_lang::CpiContext<'a, 'b, 'c, 'info, TransferChecked>,
        _amount: u64,
        _decimals: u8,
    ) -> anchor_lang::Result<()> {
        Ok(())
    }
}

/// Stand-in for the SPL Token program id (AMM crate).
#[cfg(feature = "amm")]
pub mod token {
    pub const ID: anchor_lang::Pubkey =
        anchor_lang::pubkey!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
    /// TAX crate: `anchor_spl::token::spl_token::ID`.
    pub mod spl_token {
        pub const ID: anchor_lang::Pubkey = super::ID;
    }
}

/// Stand-in for the Associated Token program marker type (AMM crate).
#[cfg(feature = "amm")]
pub mod associated_token {
    pub struct AssociatedToken;
}

pub mod token_2022 {
    /// Stand-in for the Token-2022 program id (AMM crate).
    #[cfg(feature = "amm")]
    pub const ID: anchor_lang::Pubkey =
        anchor_lang::pubkey!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");

    pub mod spl_token_2022 {
        /// Stand-ins for the Token-2022 extension parser (AMM crate). Only named by the mint
        /// policy helper, which the model treats as opaque.
        #[cfg(feature = "amm")]
        pub mod extension {
            #[derive(Clone, Copy)]
            pub struct PodU16(pub [u8; 2]);
            #[derive(Clone, Copy)]
            pub struct PodU64(pub [u8; 8]);
            impl From<PodU16> for u16 {
                fn from(p: PodU16) -> u16 {
                    u16::from_le_bytes(p.0)
                }
            }
            impl From<PodU64> for u64 {
                fn from(p: PodU64) -> u64 {
                    u64::from_le_bytes(p.0)
                }
            }
            #[derive(Clone, Copy, PartialEq, Eq)]
            pub enum ExtensionType {
                Uninitialized,
                TransferFeeConfig,
            }
            pub struct ProgramError;
            pub struct StateWithExtensions<'data, S> {
                pub base: S,
                pub tlv_data: &'data [u8],
            }
            impl<'data, S> StateWithExtensions<'data, S> {
                pub fn unpack(_input: &'data [u8]) -> Result<Self, ProgramError> {
                    Err(ProgramError)
                }
            }
            pub trait BaseStateWithExtensions<S> {
                fn get_extension_types(&self) -> Result<Vec<ExtensionType>, ProgramError>;
                fn get_extension<V>(&self) -> Result<&V, ProgramError>;
            }
            impl<'data, S> BaseStateWithExtensions<S> for StateWithExtensions<'data, S> {
                fn get_extension_types(&self) -> Result<Vec<ExtensionType>, ProgramError> {
                    Err(ProgramError)
                }
                fn get_extension<V>(&self) -> Result<&V, ProgramError> {
                    Err(ProgramError)
                }
            }
            pub mod transfer_fee {
                use super::{PodU16, PodU64};
                pub struct TransferFee {
                    pub epoch: PodU64,
                    pub maximum_fee: PodU64,
                    pub transfer_fee_basis_points: PodU16,
                }
                pub struct TransferFeeConfig {
                    pub older_transfer_fee: TransferFee,
                    pub newer_transfer_fee: TransferFee,
                }
            }
        }
        #[cfg(feature = "amm")]
        pub mod state {
            pub struct Mint;
        }
        pub mod instruction {
            use anchor_lang::solana_program::instruction::Instruction;
            use anchor_lang::{KeyRef, Pubkey};
            /// Stand-in for `spl_token_2022::instruction::transfer_checked` (builds the
            /// instruction; moves nothing). Only reached through the opaque CPI helper (gap S17).
            #[allow(clippy::too_many_arguments)]
            pub fn transfer_checked(
                token_program_id: KeyRef,
                _source: KeyRef,
                _mint: KeyRef,
                _destination: KeyRef,
                _authority: KeyRef,
                _signers: &[&Pubkey],
                _amount: u64,
                _decimals: u8,
            ) -> anchor_lang::Result<Instruction> {
                Ok(Instruction { program_id: *token_program_id, accounts: Vec::new(), data: Vec::new() })
            }
        }
    }
}
