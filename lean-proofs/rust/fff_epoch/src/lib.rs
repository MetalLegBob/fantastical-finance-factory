//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! epoch program at the pinned commit. `state` exposes only `enums` (all the helpers use); the
//! live state/mod.rs also re-exports three account structs the helpers never touch.
pub mod constants;
pub mod helpers {
    pub mod carnage;
    pub mod tax_derivation;
}
pub mod state {
    pub mod enums;
    pub use enums::*;
}
