//! STAND-IN for the parts of `anchor_lang` that the copied staking files name (hand-written).
//! Each item is listed in docs/gap-report.md. Function bodies in this crate are NOT used by the
//! proofs: Aeneas sees this crate as foreign, so its functions are opaque in Lean.
#![feature(try_trait_v2)]
pub use anchor_attr::{account, error_code, event, Accounts};
#[cfg(feature = "amm")]
pub use anchor_attr::{AnchorDeserialize, AnchorSerialize, InitSpace};
#[cfg(all(feature = "epoch_sm", not(feature = "amm")))]
pub use anchor_attr::{AnchorDeserialize, AnchorSerialize};

/// Stand-in for `solana_program::pubkey::Pubkey` (32 bytes). Not used by the maths.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
#[cfg_attr(feature = "amm", derive(PartialOrd, Ord))]
pub struct Pubkey(pub [u8; 32]);

impl Pubkey {
    /// As `Pubkey::to_bytes`.
    pub const fn to_bytes(&self) -> [u8; 32] {
        self.0
    }
    /// Stand-in for `Pubkey::find_program_address`. Only named by PDA helpers in the copied
    /// constants files, which the proofs never reach. Not a real derivation.
    pub fn find_program_address(_seeds: &[&[u8]], _program_id: &Pubkey) -> (Pubkey, u8) {
        (Pubkey([0; 32]), 0)
    }
}

/// Epoch state-machine crate: `Pubkey::as_ref` (its 32 bytes), as the real `AsRef<[u8]>`.
#[cfg(feature = "epoch_sm")]
impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// As `Pubkey::from_str` (base58). Only named by the copied constants files.
impl core::str::FromStr for Pubkey {
    type Err = ();
    fn from_str(s: &str) -> core::result::Result<Self, ()> {
        Ok(__pubkey_from_str(s))
    }
}

/// Compile-time base58 decode into 32 bytes, like the real `pubkey!`.
#[doc(hidden)]
pub const fn __pubkey_from_str(s: &str) -> Pubkey {
    const ALPHA: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let b = s.as_bytes();
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < b.len() {
        let mut d = 0;
        while d < 58 && ALPHA[d] != b[i] {
            d += 1;
        }
        if d == 58 {
            panic!("pubkey!: invalid base58");
        }
        let mut carry = d as u32;
        let mut k = 32;
        while k > 0 {
            k -= 1;
            let v = out[k] as u32 * 58 + carry;
            out[k] = (v & 0xff) as u8;
            carry = v >> 8;
        }
        if carry != 0 {
            panic!("pubkey!: more than 32 bytes");
        }
        i += 1;
    }
    Pubkey(out)
}

/// Stand-in for `pubkey!("...")`: decodes the base58 literal at compile time. Not used by the
/// maths, but keeps the epoch constants' compile-time key checks meaningful.
#[macro_export]
macro_rules! pubkey {
    ($s:literal) => {
        $crate::__pubkey_from_str($s)
    };
}

pub mod error {
    /// Stand-in for `anchor_lang::error::Error`. The proofs only distinguish Ok from Err; which
    /// error is raised is not modelled.
    #[derive(Clone, Copy, Debug)]
    pub struct Error;
}

/// `anchor_lang::Result<T>`.
pub type Result<T> = core::result::Result<T, error::Error>;

/// Stand-in for `error!(e)`: converts an error-code enum into `Error`.
#[macro_export]
macro_rules! error {
    ($e:expr) => {
        $crate::error::Error::from($e)
    };
}

/// Stand-in for the Clock sysvar. Only `slot` and `unix_timestamp` are read by the copied code.
#[derive(Clone, Copy, Debug, Default)]
pub struct Clock {
    pub slot: u64,
    pub unix_timestamp: i64,
}

impl Clock {
    /// OPAQUE to the proofs (foreign crate): every theorem holds for any result of `Clock::get`.
    pub fn get() -> Result<Clock> {
        Ok(Clock::default())
    }
}

/// Stand-in for `Signer<'info>`: the signer's key and lamports (as Anchor's `Signer`, which
/// derefs to its `AccountInfo`).
pub type Signer<'info> = SignerData;

/// The data behind `Signer<'info>` (region-free, see `AccountInfo`).
pub struct SignerData {
    pub info: AccountInfoData,
}

impl SignerData {
    /// As Anchor's `Key::key`.
    pub fn key(&self) -> Pubkey {
        *self.info.key
    }
    /// As `ToAccountInfo::to_account_info` (a clone of the signer's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
    /// As `AccountInfo::lamports`.
    pub fn lamports(&self) -> u64 {
        self.info.lamports.0
    }
    /// As `AccountInfo::try_borrow_mut_lamports` (the real one can fail if already borrowed).
    pub fn try_borrow_mut_lamports(&mut self) -> LamportsBorrow<'_> {
        LamportsBorrow { r: &mut self.info.lamports }
    }
}

/// Stand-in for `AccountInfo<'info>`: key and lamport balance. Real `AccountInfo` keeps lamports
/// in an `Rc<RefCell<&mut u64>>`; the stand-in owns the number and hands out `&mut` access.
///
/// `AccountInfo<'info>` is an alias whose lifetime is unused: Aeneas fails to join branches in a
/// handler that holds `ctx.remaining_accounts: &[AccountInfo<'info>]` when the element type
/// carries a region (even a phantom one), so the data type itself has none.
#[cfg(not(feature = "info_region"))]
pub type AccountInfo<'info> = AccountInfoData;

/// With feature `info_region` (used by the Tax crate only), `AccountInfo<'info>` keeps its
/// lifetime, as the real one does. The live `split.rs` declares a struct generic over `'info`
/// that uses it only through `AccountInfo<'info>`, which Rust rejects if the alias drops it.
#[cfg(feature = "info_region")]
#[derive(Clone)]
pub struct AccountInfo<'info> {
    pub key: KeyRef,
    pub lamports: Lamports,
    pub is_signer: bool,
    pub is_writable: bool,
    pub _p: core::marker::PhantomData<&'info ()>,
}

#[cfg(feature = "info_region")]
impl<'info> AccountInfo<'info> {
    /// As Anchor's `Key::key` for `AccountInfo`.
    pub fn key(&self) -> Pubkey {
        *self.key
    }
}

#[derive(Clone)]
pub struct AccountInfoData {
    pub key: KeyRef,
    pub lamports: Lamports,
    pub is_signer: bool,
    pub is_writable: bool,
    /// AMM crate: the owning program, as the real `AccountInfo::owner` (`&Pubkey`).
    #[cfg(feature = "amm")]
    pub owner: OwnerRef,
    /// Vote crate: the account's data bytes, as the real `AccountInfo::data`.
    #[cfg(feature = "vote")]
    pub data: Vec<u8>,
}

/// The real `AccountInfo::key` is a `&'info Pubkey`. The stand-in holds the key by value and
/// derefs to it, so `*info.key` and `info.key` read the same as in the live code.
#[derive(Clone, Copy)]
pub struct KeyRef(pub Pubkey);

impl core::ops::Deref for KeyRef {
    type Target = Pubkey;
    fn deref(&self) -> &Pubkey {
        &self.0
    }
}

impl AccountInfoData {
    /// As Anchor's `Key::key` for `AccountInfo`.
    pub fn key(&self) -> Pubkey {
        *self.key
    }
    /// As `AccountInfo::try_borrow_data` (AMM crate). OPAQUE to the proofs: theorems hold for any
    /// data (or an error).
    ///
    /// The real call returns `Result<Ref<&mut [u8]>, ProgramError>`; as with
    /// `try_borrow_mut_lamports`, the stand-in returns its own `Try` type so `?` yields the data
    /// (Aeneas cannot translate `?` on a `Result` that holds a borrow).
    #[cfg(any(feature = "amm", feature = "epoch_sm"))]
    pub fn try_borrow_data(&self) -> DataBorrow {
        DataBorrow { r: Vec::new() }
    }
    /// Epoch state-machine crate: `ToAccountInfo::to_account_info` on an `AccountInfo` (a clone).
    #[cfg(feature = "epoch_sm")]
    pub fn to_account_info(&self) -> AccountInfoData {
        self.clone()
    }
    /// As `AccountInfo::lamports`.
    pub fn lamports(&self) -> u64 {
        self.lamports.0
    }
    /// As `AccountInfo::try_borrow_mut_lamports`.
    pub fn try_borrow_mut_lamports(&mut self) -> LamportsBorrow<'_> {
        LamportsBorrow { r: &mut self.lamports }
    }
}

/// Result of `try_borrow_mut_lamports`. The real one is `Result<RefMut<&mut u64>, ProgramError>`;
/// `?` on it yields the mutable balance. Aeneas cannot yet translate `?` on a `Result` holding a
/// `&mut` (its library `Try::branch` for `Result` has no write-back), so the stand-in uses its
/// own `Try` type with the same `?` behaviour. It never fails: in the copied handlers each borrow
/// is taken once, with no other borrow live, so the real call cannot fail there either.
pub struct LamportsBorrow<'a> {
    pub r: &'a mut Lamports,
}

impl<'a> core::ops::FromResidual<core::result::Result<core::convert::Infallible, error::Error>>
    for LamportsBorrow<'a>
{
    fn from_residual(_r: core::result::Result<core::convert::Infallible, error::Error>) -> Self {
        unreachable!()
    }
}

impl<'a> core::ops::Try for LamportsBorrow<'a> {
    type Output = &'a mut Lamports;
    type Residual = core::result::Result<core::convert::Infallible, error::Error>;
    fn from_output(r: &'a mut Lamports) -> Self {
        LamportsBorrow { r }
    }
    fn branch(self) -> core::ops::ControlFlow<Self::Residual, &'a mut Lamports> {
        core::ops::ControlFlow::Continue(self.r)
    }
}

/// AMM crate: `AccountInfo::owner`. The real field is a `&Pubkey`; the stand-in holds the key
/// and derefs to it (`*info.owner`), and compares with a `&Pubkey` (`info.owner == &id`).
#[cfg(feature = "amm")]
#[derive(Clone, Copy)]
pub struct OwnerRef(pub Pubkey);
#[cfg(feature = "amm")]
impl core::ops::Deref for OwnerRef {
    type Target = Pubkey;
    fn deref(&self) -> &Pubkey {
        &self.0
    }
}
#[cfg(feature = "amm")]
impl<'a> PartialEq<&'a Pubkey> for OwnerRef {
    fn eq(&self, other: &&'a Pubkey) -> bool {
        self.0 == **other
    }
}

/// Result of `try_borrow_data` (AMM crate). `?` yields the data, as an owned copy (reading it is
/// the same as reading the borrow; Aeneas fails on a borrow handed out by a `&self` call here);
/// `map_err` as on a `Result`. OPAQUE to the proofs, like every function of this crate.
#[cfg(any(feature = "amm", feature = "epoch_sm"))]
pub struct DataBorrow {
    pub r: Vec<u8>,
}

#[cfg(any(feature = "amm", feature = "epoch_sm"))]
impl DataBorrow {
    pub fn map_err<E, F: FnOnce(error::Error) -> E>(self, _f: F) -> core::result::Result<Vec<u8>, E> {
        Ok(self.r)
    }
}

#[cfg(any(feature = "amm", feature = "epoch_sm"))]
impl core::ops::FromResidual<core::result::Result<core::convert::Infallible, error::Error>>
    for DataBorrow
{
    fn from_residual(_r: core::result::Result<core::convert::Infallible, error::Error>) -> Self {
        unreachable!()
    }
}

#[cfg(any(feature = "amm", feature = "epoch_sm"))]
impl core::ops::Try for DataBorrow {
    type Output = Vec<u8>;
    type Residual = core::result::Result<core::convert::Infallible, error::Error>;
    fn from_output(r: Vec<u8>) -> Self {
        DataBorrow { r }
    }
    fn branch(self) -> core::ops::ControlFlow<Self::Residual, Vec<u8>> {
        core::ops::ControlFlow::Continue(self.r)
    }
}

/// A lamport balance. With `x = try_borrow_mut_lamports()?`, `**x = v` writes the balance, as with
/// the real `RefMut<&mut u64>`. (A single-level borrow: Aeneas does not support nested ones.)
#[derive(Clone)]
pub struct Lamports(pub u64);

impl core::ops::Deref for Lamports {
    type Target = u64;
    fn deref(&self) -> &u64 {
        &self.0
    }
}

impl core::ops::DerefMut for Lamports {
    fn deref_mut(&mut self) -> &mut u64 {
        &mut self.0
    }
}

/// Stand-in for `Program<'info, T>` (program account; nothing is read from it).
#[cfg(not(feature = "epoch_sm"))]
pub struct Program<'info, T> {
    pub _p: core::marker::PhantomData<(&'info (), T)>,
}

/// Epoch state-machine crate: `Program<'info, T>` also holds the program account's `AccountInfo`
/// (the real one wraps it), because the handlers pass `vrf_program.to_account_info()` and
/// `system_program.to_account_info()` to CPIs. `program` holds a value of the marker type (see
/// `Interface`: Aeneas loses a type parameter that appears only inside a `PhantomData`).
#[cfg(feature = "epoch_sm")]
pub struct Program<'info, T> {
    pub program: T,
    pub info: AccountInfoData,
    pub _p: core::marker::PhantomData<&'info ()>,
}

#[cfg(feature = "epoch_sm")]
impl<'info, T> Program<'info, T> {
    /// As `ToAccountInfo::to_account_info` (a clone of the program account's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
}

/// Epoch state-machine crate: `SystemAccount<'info>` (a system-owned account: key and lamports,
/// as `Signer` holds them). The real type wraps an `AccountInfo` too.
#[cfg(feature = "epoch_sm")]
pub type SystemAccount<'info> = SignerData;

/// Epoch state-machine crate: `Account::key` (Anchor's `Key::key`, through the `AccountInfo`).
#[cfg(all(feature = "epoch_sm", not(feature = "amm")))]
impl<'info, T> Account<'info, T> {
    pub fn key(&self) -> Pubkey {
        *self.info.key
    }
}

/// Epoch state-machine crate: `CpiContext` (only built for the opaque ORAO `request_v2` CPI).
#[cfg(all(feature = "epoch_sm", not(feature = "amm")))]
pub struct CpiContext<'a, 'b, 'c, 'info, T> {
    pub accounts: T,
    pub program: AccountInfo<'info>,
    pub signer_seeds: &'a [&'b [&'c [u8]]],
    pub _p: core::marker::PhantomData<&'info ()>,
}
#[cfg(all(feature = "epoch_sm", not(feature = "amm")))]
impl<'a, 'b, 'c, 'info, T> CpiContext<'a, 'b, 'c, 'info, T> {
    pub fn new(program: AccountInfo<'info>, accounts: T) -> Self {
        CpiContext { accounts, program, signer_seeds: &[], _p: core::marker::PhantomData }
    }
}

/// Stand-in for the System program marker type.
pub struct System;

pub mod solana_program {
    pub mod instruction {
        use crate::Pubkey;
        /// Stand-in for `AccountMeta`.
        pub struct AccountMeta {
            pub pubkey: Pubkey,
            pub is_signer: bool,
            pub is_writable: bool,
        }
        impl AccountMeta {
            /// As `AccountMeta::new` (writable).
            pub fn new(pubkey: Pubkey, is_signer: bool) -> Self {
                AccountMeta { pubkey, is_signer, is_writable: true }
            }
            /// As `AccountMeta::new_readonly`.
            pub fn new_readonly(pubkey: Pubkey, is_signer: bool) -> Self {
                AccountMeta { pubkey, is_signer, is_writable: false }
            }
        }
        /// Stand-in for `Instruction`.
        pub struct Instruction {
            pub program_id: Pubkey,
            pub accounts: Vec<AccountMeta>,
            pub data: Vec<u8>,
        }
    }
    pub mod program {
        /// Stand-in for `invoke_signed`. Only reached through the Token-2022 CPI helper, which the
        /// model treats as opaque (gap S17).
        pub fn invoke_signed(
            _ix: &super::instruction::Instruction,
            _account_infos: &[crate::AccountInfo<'_>],
            _signer_seeds: &[&[&[u8]]],
        ) -> crate::Result<()> {
            Ok(())
        }
    }
    pub mod system_instruction {
        /// Stand-in for `system_instruction::transfer` (builds the instruction; moves nothing).
        /// The keys are `KeyRef` (what `AccountInfo::key` is in this stand-in).
        pub fn transfer(
            from: crate::KeyRef,
            to: crate::KeyRef,
            lamports: u64,
        ) -> super::instruction::Instruction {
            let _ = (from, to, lamports);
            super::instruction::Instruction {
                program_id: crate::Pubkey([0; 32]),
                accounts: Vec::new(),
                data: Vec::new(),
            }
        }
    }
    pub mod sysvar {
        /// Stand-in for `Sysvar`: `get()` is OPAQUE to the proofs (any value, or an error).
        pub trait Sysvar: Sized {
            fn get() -> crate::Result<Self>;
        }
    }
    pub mod rent {
        /// Stand-in for the Rent sysvar. `minimum_balance` is OPAQUE to the proofs: theorems
        /// hold for any rent-exempt minimum the runtime reports.
        #[derive(Clone, Copy, Debug, Default)]
        pub struct Rent {
            pub lamports_per_byte_year: u64,
        }
        impl Rent {
            pub fn minimum_balance(&self, data_len: usize) -> u64 {
                self.lamports_per_byte_year * (128 + data_len as u64) * 2
            }
        }
        impl super::sysvar::Sysvar for Rent {
            fn get() -> crate::Result<Self> {
                Ok(Rent::default())
            }
        }
    }
}

// Non-AMM crates: the original wrappers, unchanged, at the crate root (so the generated names stay
// `anchor_lang.Account...`). The macro only adds `#[cfg(not(feature = "amm"))]` to each item.
macro_rules! not_amm { ($($i:item)*) => { $( #[cfg(not(feature = "amm"))] $i )* } }
not_amm! {
/// Stand-in for `Account<'info, T>`: the deserialised account data, reached through
/// `Deref`/`DerefMut` exactly as in Anchor. Writing it back to the account at the end of the
/// instruction (Anchor's `exit`) is not modelled: handler theorems describe the returned data.
///
/// `info` is the account's `AccountInfo` (key, lamports, flags), as the real `Account` holds
/// `info: &'info AccountInfo<'info>`. It is a copy here (see `AccountInfo`).
pub struct Account<'info, T> {
    pub data: T,
    pub info: AccountInfoData,
    pub _p: core::marker::PhantomData<&'info ()>,
}

impl<'info, T> Account<'info, T> {
    /// As `ToAccountInfo::to_account_info` (a clone of the account's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
}

/// Stand-in for `InterfaceAccount<'info, T>` (a token or mint account, deserialised).
/// `info` as in `Account` (the real one wraps an `Account`, which holds the `AccountInfo`).
pub struct InterfaceAccount<'info, T> {
    pub data: T,
    pub info: AccountInfoData,
    pub _p: core::marker::PhantomData<&'info ()>,
}

impl<'info, T> InterfaceAccount<'info, T> {
    /// As `ToAccountInfo::to_account_info` (a clone of the account's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
}

impl<'info, T> core::ops::Deref for InterfaceAccount<'info, T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.data
    }
}

/// Stand-in for `Interface<'info, T>` (the token program account). The `program` field (a value
/// of the marker type) is never read; it is there because Aeneas loses `T` when it rebuilds a
/// struct in which `T` appears only inside a `PhantomData`.
/// `info` as in `Account` (the real one wraps a `Program`, which holds the `AccountInfo`).
pub struct Interface<'info, T> {
    pub program: T,
    pub info: AccountInfoData,
    pub _p: core::marker::PhantomData<&'info ()>,
}

impl<'info, T> Interface<'info, T> {
    /// As `ToAccountInfo::to_account_info` (a clone of the program account's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
}

impl<'info, T> core::ops::Deref for Account<'info, T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.data
    }
}

impl<'info, T> core::ops::DerefMut for Account<'info, T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.data
    }
}

}

/// AMM crate: the same wrappers, with `InterfaceAccount` and `Interface` region-free (as
/// `AccountInfo` is). Aeneas fails on joins when these carry `'info`. `Account` keeps its region
/// (every accounts struct must name `'info` in some field).
#[cfg(feature = "amm")]
mod accounts_regionfree {
use super::*;
/// Stand-in for `Account<'info, T>`: the deserialised account data, reached through
/// `Deref`/`DerefMut` exactly as in Anchor. Writing it back to the account at the end of the
/// instruction (Anchor's `exit`) is not modelled: handler theorems describe the returned data.
///
/// `info` is the account's `AccountInfo` (key, lamports, flags), as the real `Account` holds
/// `info: &'info AccountInfo<'info>`. It is a copy here (see `AccountInfo`).
/// `Account` keeps its region (every accounts struct needs one field that names `'info`).
pub struct Account<'info, T> {
    pub data: T,
    pub info: AccountInfoData,
    pub _p: core::marker::PhantomData<&'info ()>,
}

impl<'info, T> Account<'info, T> {
    /// As `ToAccountInfo::to_account_info` (a clone of the account's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
    /// As Anchor's `Key::key` (AMM crate).
    pub fn key(&self) -> Pubkey {
        *self.info.key
    }
    /// As `AccountsExit::exit` (AMM crate): serialises the data back into the account. OPAQUE to
    /// the proofs (it can fail; it changes nothing the model tracks). Takes the program id by
    /// value (`Context::program_id` is a `Pubkey` here; the real one is a `&Pubkey`).
    pub fn exit<P>(&self, _program_id: P) -> Result<()> {
        Ok(())
    }
}

/// Stand-in for `InterfaceAccount<'info, T>` (a token or mint account, deserialised), AMM
/// crate. Each account type names its own concrete wrapper (`anchor_spl`'s `MintAccount`,
/// `TokenAccountAccount`) that holds the fields the live code reads (`mint_a.decimals`,
/// `caller_faction.mint`), so the model reads them directly instead of through an opaque
/// `Deref` call.
pub trait InterfaceAccountType {
    type Acc;
}
pub type InterfaceAccount<'info, T> = <T as InterfaceAccountType>::Acc;

/// Stand-in for `Interface<'info, T>` (the token program account). The `program` field (a value
/// of the marker type) is never read; it is there because Aeneas loses `T` when it rebuilds a
/// struct in which `T` appears only inside a `PhantomData`.
/// `info` as in `Account` (the real one wraps a `Program`, which holds the `AccountInfo`).
pub type Interface<'info, T> = InterfaceData<T>;

/// AMM crate: the data behind `Interface<'info, T>`, without a region.
pub struct InterfaceData<T> {
    pub program: T,
    pub info: AccountInfoData,
    /// The program account's key as a `&Pubkey`, as the real `Interface` gives through `Deref`
    /// to its `AccountInfo` (`initialize_pool` passes `token_program_a.key` where a `&Pubkey`
    /// is expected). In the model it is a separate copy of `info.key`; Anchor makes them the
    /// same account. (`AccountInfoData::key` itself stays region-free: a region in the element
    /// type of `remaining_accounts` breaks Aeneas joins.)
    pub key: &'static Pubkey,
}

impl<T> InterfaceData<T> {
    /// As `ToAccountInfo::to_account_info` (a clone of the program account's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
    /// As Anchor's `Key::key` (through `Deref` to the `AccountInfo`).
    pub fn key(&self) -> Pubkey {
        *self.info.key
    }
}


/// As `AccountDeserialize::try_deserialize` (AMM crate), for every `#[account]` type. OPAQUE to
/// the proofs: theorems hold for any deserialised value (or an error).
pub trait AccountDeserialize: Sized {
    fn try_deserialize(buf: &mut &[u8]) -> Result<Self>;
}
impl<T> AccountDeserialize for T {
    fn try_deserialize(_buf: &mut &[u8]) -> Result<T> {
        Err(error::Error)
    }
}

/// Stand-in for `CpiContext` (AMM crate; only built inside the opaque SPL transfer helper).
pub struct CpiContext<'a, 'b, 'c, 'info, T> {
    pub accounts: T,
    pub program: AccountInfo<'info>,
    pub signer_seeds: &'a [&'b [&'c [u8]]],
    pub _p: core::marker::PhantomData<&'info ()>,
}
impl<'a, 'b, 'c, 'info, T> CpiContext<'a, 'b, 'c, 'info, T> {
    pub fn new(program: AccountInfo<'info>, accounts: T) -> Self {
        CpiContext { accounts, program, signer_seeds: &[], _p: core::marker::PhantomData }
    }
    pub fn new_with_signer(
        program: AccountInfo<'info>,
        accounts: T,
        signer_seeds: &'a [&'b [&'c [u8]]],
    ) -> Self {
        CpiContext { accounts, program, signer_seeds, _p: core::marker::PhantomData }
    }
}

impl<'info, T> core::ops::Deref for Account<'info, T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.data
    }
}

impl<'info, T> core::ops::DerefMut for Account<'info, T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.data
    }
}

}
#[cfg(feature = "amm")]
pub use accounts_regionfree::*;

/// Stand-in for the BPF upgradeable loader's `ProgramData` account (read only by an account
/// constraint of `initialize_stake_pool`, which is outside the model).
pub struct ProgramData {
    pub upgrade_authority_address: Option<Pubkey>,
}

/// Stand-in for `Context`: only the `accounts` field, which is all the handlers read.
/// As `anchor_lang::Bumps`: the bump seeds found for an accounts struct.
pub trait Bumps {
    type Bumps;
}

pub struct Context<'a, 'b, 'c, 'info, T: Bumps> {
    /// AMM crate: the executing program's id (only passed to `exit`). A `Pubkey` here; the real
    /// field is a `&Pubkey`.
    #[cfg(feature = "amm")]
    pub program_id: Pubkey,
    pub accounts: &'b mut T,
    pub bumps: T::Bumps,
    pub remaining_accounts: &'c [AccountInfo<'info>],
    pub _p: core::marker::PhantomData<(&'a (), &'info ())>,
}

/// `require!(cond, err)`: return `Err(error!(err))` unless `cond` holds (as Anchor).
#[macro_export]
macro_rules! require {
    ($cond:expr, $err:expr $(,)?) => {
        if !($cond) {
            return ::core::result::Result::Err($crate::error!($err));
        }
    };
}

/// `require_keys_eq!(a, b, err)`: return `Err(error!(err))` unless the keys are equal (as Anchor).
#[macro_export]
macro_rules! require_keys_eq {
    ($a:expr, $b:expr, $err:expr $(,)?) => {
        if $a != $b {
            return ::core::result::Result::Err($crate::error!($err));
        }
    };
}

/// `require_keys_neq!(a, b, err)`: return `Err(error!(err))` if the keys are equal (as Anchor).
#[macro_export]
macro_rules! require_keys_neq {
    ($a:expr, $b:expr, $err:expr $(,)?) => {
        if $a == $b {
            return ::core::result::Result::Err($crate::error!($err));
        }
    };
}

/// `emit!` and `msg!`: logging only, no effect on account state. Stand-ins discard their input.
#[macro_export]
macro_rules! emit {
    ($($t:tt)*) => {};
}
#[macro_export]
macro_rules! msg {
    ($($t:tt)*) => {};
}

pub mod prelude {
    pub use crate::error::Error;
    pub use crate::{
        account, emit, error, error_code, event, msg, require, Account, AccountInfo, Accounts,
        Bumps, Clock, Context, Interface, InterfaceAccount, Program, ProgramData, Pubkey, Result, Signer,
        System,
    };
    pub use crate::solana_program::instruction::AccountMeta;
    pub use crate::{pubkey, require_keys_eq};
    #[cfg(feature = "amm")]
    pub use crate::{
        AccountDeserialize, AnchorDeserialize, AnchorSerialize, CpiContext, InitSpace,
    };
    #[cfg(all(feature = "epoch_sm", not(feature = "amm")))]
    pub use crate::{AnchorDeserialize, AnchorSerialize, CpiContext, SystemAccount};
    #[cfg(feature = "epoch_sm")]
    pub use crate::require_keys_neq;
    pub use crate::{err, UncheckedAccount};
}

// ---- Additions for the conversion vault and transfer hook crates (batch vaulthook). Kept at the
// end of the file so the line numbers that earlier models cite stay unchanged.

impl Pubkey {
    /// As `Pubkey::from_str_const` (vault crate): compile-time base58 decode, like `pubkey!`.
    pub const fn from_str_const(s: &str) -> Pubkey {
        __pubkey_from_str(s)
    }
}

/// As `Pubkey`'s `AsRef<[u8]>` (its 32 bytes; hook crate, for PDA seeds). The epoch_sm build
/// defines the same impl near the top of the file.
#[cfg(not(feature = "epoch_sm"))]
impl AsRef<[u8]> for Pubkey {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

/// The System program id (all zero bytes), as `anchor_lang::system_program::ID`.
pub mod system_program {
    pub const ID: crate::Pubkey = crate::Pubkey([0; 32]);
}

impl AccountInfoData {
    /// As `ToAccountInfo::to_account_info` on an `UncheckedAccount` (vault and hook crates): a clone.
    /// The epoch_sm build defines the same method in the first `impl AccountInfoData`.
    #[cfg(not(feature = "epoch_sm"))]
    pub fn to_account_info(&self) -> AccountInfoData {
        self.clone()
    }
    /// As `AccountInfo::data_is_empty` (hook crate). OPAQUE to the proofs: theorems hold for any
    /// answer, as a fixed function of the account.
    pub fn data_is_empty(&self) -> bool {
        true
    }
}

/// `err!(e)`: the value `Err(error!(e))` (as Anchor).
#[macro_export]
macro_rules! err {
    ($e:expr $(,)?) => {
        ::core::result::Result::Err($crate::error!($e))
    };
}

/// Stand-in for `UncheckedAccount<'info>` (vault and hook crates): the `AccountInfo`, plus a
/// phantom `'info` (the live `TransferHook<'info>` accounts struct names `'info` only through
/// `InterfaceAccount` and `UncheckedAccount`, and Rust rejects an unused lifetime).
pub struct UncheckedAccount<'info> {
    pub info: AccountInfoData,
    pub _p: core::marker::PhantomData<&'info ()>,
}
impl<'info> UncheckedAccount<'info> {
    /// As `ToAccountInfo::to_account_info` (a clone of the account's `AccountInfo`).
    pub fn to_account_info(&self) -> AccountInfoData {
        self.info.clone()
    }
    /// As Anchor's `Key::key`.
    pub fn key(&self) -> Pubkey {
        *self.info.key
    }
}
