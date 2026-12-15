//! Wiring only (hand-written). As the live `helpers/mod.rs`, except that `split` is the
//! stand-in `split_standin.rs`: Aeneas cannot translate the live `split.rs` (its
//! `match accts.source_signer_seeds` on an `Option<&…>` behind `&` fails with "Unreachable"),
//! and with the region-free `AccountInfo` the live struct's `'info` would be unused. The stand-in
//! declares the same struct fields and the same function signature; the function is OPAQUE
//! (gap X1). The live `split.rs` is still pinned for reference (target 2, by reading).
pub mod faction_pool_reader;
pub mod pool_reader;
#[path = "split_standin.rs"]
pub mod split;
pub mod tax_math;
