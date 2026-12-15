//! Wiring only (hand-written): the live taxed swap lanes. (The live `mod.rs` also declares
//! initialize_wsol_intermediary, swap_exempt, swap_arb_wallet, withdraw_sweep and
//! distribute_swept, which are not copied here.)
pub mod swap_sol_buy;
pub mod swap_sol_sell;
