//! STAND-IN (hand-written) for the live `helpers/split.rs`: the same struct (fields and types,
//! minus the `'info` parameter, see helpers/mod.rs) and the same function signature. The body is
//! not used: `execute_split_distribution` is OPAQUE to the proofs (gap X1).
use anchor_lang::prelude::*;

pub struct SplitDistributionAccounts<'a> {
    pub source: &'a AccountInfo<'a>,
    pub source_signer_seeds: Option<&'a [&'a [u8]]>,
    pub staking_escrow: &'a AccountInfo<'a>,
    pub stake_pool: &'a AccountInfo<'a>,
    pub tax_authority: &'a AccountInfo<'a>,
    pub tax_authority_bump: u8,
    pub carnage_vault: &'a AccountInfo<'a>,
    pub treasury: &'a AccountInfo<'a>,
    pub staking_program: &'a AccountInfo<'a>,
    pub system_program: &'a AccountInfo<'a>,
}

/// As the live `execute_split_distribution(accts, tax_amount) -> Result<(staking, carnage,
/// treasury)>`. OPAQUE.
pub fn execute_split_distribution(
    accts: &SplitDistributionAccounts,
    tax_amount: u64,
) -> Result<(u64, u64, u64)> {
    let _ = (accts, tax_amount);
    Ok((0, 0, 0))
}
