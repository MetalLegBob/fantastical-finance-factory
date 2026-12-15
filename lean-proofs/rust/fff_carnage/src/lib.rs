//! Wiring only (hand-written). Every other file in this crate is a byte-identical copy of the live
//! epoch program at the pinned commit (the Carnage execution path, `expire_carnage`, and the
//! state they read). The instruction modules are wired one by one (the live
//! instructions/mod.rs also declares the other instructions, not copied here).
pub mod constants;
pub mod errors;
pub mod events;
pub mod state;
pub mod helpers {
    pub mod carnage_execution;
}
pub mod instructions {
    pub mod execute_carnage;
    pub mod execute_carnage_atomic;
    pub mod expire_carnage;
}
