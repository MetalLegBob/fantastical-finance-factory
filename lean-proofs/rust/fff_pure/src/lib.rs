//! Byte-identical copies of the live program's pure helper files, for extraction to Lean.
//! Source commit and file hashes: ../../../pins.toml. Never edit amm_math.rs or tax_math.rs;
//! any rewrite Aeneas needs goes in a separate file and is listed in docs/gap-report.md.
pub mod amm_math;
pub mod tax_math;
