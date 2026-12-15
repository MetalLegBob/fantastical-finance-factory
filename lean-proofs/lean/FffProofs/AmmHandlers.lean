/- Handler-level inversions for the four live AMM instructions that write a pool's `PoolState`
   (`programs/amm/src/instructions/{initialize_pool,swap_sol_pool,add_liquidity_double_sided,
   remove_liquidity_double_sided}.rs` at commit 09fa2c6fc, byte-identical copies in
   `rust/fff_amm/src/instructions/`, pinned in `pins.toml`).

   Each theorem starts from "the handler returned `Ok`" and recovers, with nothing assumed:
     * every check that had to pass (amounts > 0, share in 1..=9999, the ArbConfig owner,
       authority and wallet checks, the mint-policy checks, slippage, the k check);
     * the exact new reserves (as the results of the checked u64 adds/subs the code runs) and
       the rest of the pool record (unchanged except `locked := false`, or the fresh record for
       `initialize_pool`);
     * every token CPI: which helper (`transfer_t22_checked` when the stored token program is
       Token-2022, else `transfer_spl`), its accounts, amount, decimals and signer seeds
       (`poolSeeds` = `[POOL_SEED, mint_a, mint_b, [bump]]` for pool-signed legs, none for
       user/admin/wallet-signed legs), and that it returned `Ok`.
   Opaque here (gap report A12, A16, A19, A22, A31-A33): the mint-policy check, the two transfer
   helpers, `Clock::get`, the ArbConfig account read and `exit`. Their results are case-split, so
   every theorem holds whatever they return. Anchor's account constraints (`has_one`, seeds,
   `!pool.locked`, ...) run before the handler and are not modelled. -/
import FffProofs.AmmLemmas
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm

/-! ## `initialize_pool` -/

abbrev InitCtx := anchor_lang.Context instructions.initialize_pool.InitializePool
  instructions.initialize_pool.InitializePoolBumps

set_option hygiene false in
/- The tail of `initialize_pool` after side A's deposit: side B's deposit, the fee bound, and the
   final write. -/
macro "init_tail" : tactic => `(tactic| (
  by_cases htb : ctx.accounts.token_program_b.info.key = T22ID
  · amm_simp
    cases hxb : helpers.transfers.transfer_t22_checked ctx.accounts.token_program_b.info
          ctx.accounts.source_b.info ctx.accounts.mint_b.info ctx.accounts.vault_b.info
          ctx.accounts.admin.info b ctx.accounts.mint_b.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r5 =>
    cases r5 with
    | Err e => amm_simp
    | Ok u5 =>
    cases u5
    amm_simp
    by_cases hf : fee.val ≤ constants.MAX_LP_FEE_BPS.val
    swap; · amm_simp
    cases pt <;> amm_simp <;> subst h <;> simp_all
  · amm_simp
    cases hxb : helpers.transfers.transfer_spl ctx.accounts.token_program_b.info
          ctx.accounts.source_b.info ctx.accounts.mint_b.info ctx.accounts.vault_b.info
          ctx.accounts.admin.info b ctx.accounts.mint_b.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r5 =>
    cases r5 with
    | Err e => amm_simp
    | Ok u5 =>
    cases u5
    amm_simp
    by_cases hf : fee.val ≤ constants.MAX_LP_FEE_BPS.val
    swap; · amm_simp
    cases pt <;> amm_simp <;> subst h <;> simp_all))

theorem init_ok_inv (ctx ctx' : InitCtx) (fee : U16) (a b : U64)
    (h : instructions.initialize_pool.handler ctx fee a b = ok (.Ok (), ctx')) :
    ∃ pt,
      anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp ctx.accounts.mint_a.info.key
        ctx.accounts.mint_b.info.key = ok (some .lt) ∧
      ctx.accounts.mint_a.info.key ≠ ctx.accounts.mint_b.info.key ∧
      0 < a.val ∧ 0 < b.val ∧ fee.val ≤ constants.MAX_LP_FEE_BPS.val ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info = ok (.Ok ()) ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info = ok (.Ok ()) ∧
      instructions.initialize_pool.infer_pool_type ctx.accounts.token_program_a.key
        ctx.accounts.token_program_b.key = ok (.Ok pt) ∧
      -- side A deposit: token program A, admin's source A → vault A, amount a, mint A's decimals,
      -- signed by the admin (no PDA seeds)
      (ctx.accounts.token_program_a.info.key = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_a.info
          ctx.accounts.source_a.info ctx.accounts.mint_a.info ctx.accounts.vault_a.info
          ctx.accounts.admin.info a ctx.accounts.mint_a.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.token_program_a.info.key ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_a.info
          ctx.accounts.source_a.info ctx.accounts.mint_a.info ctx.accounts.vault_a.info
          ctx.accounts.admin.info a ctx.accounts.mint_a.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ())) ∧
      (ctx.accounts.token_program_b.info.key = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_b.info
          ctx.accounts.source_b.info ctx.accounts.mint_b.info ctx.accounts.vault_b.info
          ctx.accounts.admin.info b ctx.accounts.mint_b.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.token_program_b.info.key ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_b.info
          ctx.accounts.source_b.info ctx.accounts.mint_b.info ctx.accounts.vault_b.info
          ctx.accounts.admin.info b ctx.accounts.mint_b.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ())) ∧
      ctx'.accounts.pool.data =
        { pool_type := pt, mint_a := ctx.accounts.mint_a.info.key,
          mint_b := ctx.accounts.mint_b.info.key, vault_a := ctx.accounts.vault_a.info.key,
          vault_b := ctx.accounts.vault_b.info.key, reserve_a := a, reserve_b := b,
          lp_fee_bps := fee, initialized := true, locked := ctx.accounts.pool.data.locked,
          bump := ctx.bumps.pool, vault_a_bump := ctx.bumps.vault_a,
          vault_b_bump := ctx.bumps.vault_b,
          token_program_a := ctx.accounts.token_program_a.info.key,
          token_program_b := ctx.accounts.token_program_b.info.key } ∧
      ctx'.remaining_accounts = ctx.remaining_accounts := by
  unfold instructions.initialize_pool.handler at h
  cases hlt : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp ctx.accounts.mint_a.info.key ctx.accounts.mint_b.info.key with
  | vis i k => amm_simp
  | div => amm_simp
  | ret o =>
  by_cases ho : o = some .lt
  swap; · amm_simp
  subst ho
  by_cases hne : ctx.accounts.mint_a.info.key = ctx.accounts.mint_b.info.key
  · rw [hne] at hlt; amm_simp
  by_cases ha : 0 < a.val
  swap; · amm_simp
  by_cases hb : 0 < b.val
  swap; · amm_simp
  amm_simp
  cases hv1 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r1 =>
  cases r1 with
  | Err e => amm_simp
  | Ok u1 =>
  cases u1
  amm_simp
  cases hv2 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r2 =>
  cases r2 with
  | Err e => amm_simp
  | Ok u2 =>
  cases u2
  amm_simp
  cases hpt : instructions.initialize_pool.infer_pool_type ctx.accounts.token_program_a.key
      ctx.accounts.token_program_b.key with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r3 =>
  cases r3 with
  | Err e => amm_simp
  | Ok pt =>
  amm_simp
  refine ⟨pt, rfl, hne, ha, hb, ?_⟩
  by_cases hta : ctx.accounts.token_program_a.info.key = T22ID
  · amm_simp
    cases hxa : helpers.transfers.transfer_t22_checked ctx.accounts.token_program_a.info
          ctx.accounts.source_a.info ctx.accounts.mint_a.info ctx.accounts.vault_a.info
          ctx.accounts.admin.info a ctx.accounts.mint_a.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r4 =>
    cases r4 with
    | Err e => amm_simp
    | Ok u4 =>
    cases u4
    amm_simp
    init_tail
  · amm_simp
    cases hxa : helpers.transfers.transfer_spl ctx.accounts.token_program_a.info
          ctx.accounts.source_a.info ctx.accounts.mint_a.info ctx.accounts.vault_a.info
          ctx.accounts.admin.info a ctx.accounts.mint_a.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r4 =>
    cases r4 with
    | Err e => amm_simp
    | Ok u4 =>
    cases u4
    amm_simp
    init_tail

/-! ## `swap_sol_pool` -/

abbrev SwapCtx := anchor_lang.Context instructions.swap_sol_pool.SwapSolPool
  instructions.swap_sol_pool.SwapSolPoolBumps

set_option hygiene false in
macro "clock_tail" : tactic => `(tactic| (
  cases hclk : anchor_lang.Clock.get with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok c => amm_simp; subst h; simp [hta, htb]))

set_option hygiene false in
macro "swap_out_leg" tpk:term "," tp:term "," vault:term "," mint:term "," dest:term : tactic =>
  `(tactic| (
  by_cases htb : $tpk = T22ID
  · amm_simp
    cases hxb : helpers.transfers.transfer_t22_checked ($tp).info ($vault).info ($mint).info
        ($dest).info ctx.accounts.pool.info out ($mint).decimals
        (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; clock_tail
  · amm_simp
    cases hxb : helpers.transfers.transfer_spl ($tp).info ($vault).info ($mint).info
        ($dest).info ctx.accounts.pool.info out ($mint).decimals
        (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; clock_tail))

set_option hygiene false in
macro "swap_in_leg" tpk:term "," tp:term "," src:term "," mint:term "," vault:term ","
    otpk:term "," otp:term "," ovault:term "," omint:term "," odest:term : tactic =>
  `(tactic| (
  by_cases hta : $tpk = T22ID
  · amm_simp
    cases hxa : helpers.transfers.transfer_t22_checked ($tp).info ($src).info ($mint).info
        ($vault).info ctx.accounts.user.info amt ($mint).decimals
        (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; swap_out_leg $otpk, $otp, $ovault, $omint, $odest
  · amm_simp
    cases hxa : helpers.transfers.transfer_spl ($tp).info ($src).info ($mint).info
        ($vault).info ctx.accounts.user.info amt ($mint).decimals
        (Std.Array.empty (Slice (Slice U8))).to_slice with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; swap_out_leg $otpk, $otp, $ovault, $omint, $odest))

theorem swap_ok_inv_atob (ctx ctx' : SwapCtx) (amt mo : U64)
    (h : instructions.swap_sol_pool.handler ctx amt .AtoB mo = ok (.Ok (), ctx')) :
    ∃ eff out ra' rb',
      0 < amt.val ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info = ok (.Ok ()) ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info = ok (.Ok ()) ∧
      helpers.math.calculate_effective_input amt ctx.accounts.pool.data.lp_fee_bps = ok (some eff) ∧
      helpers.math.calculate_swap_output ctx.accounts.pool.data.reserve_a
        ctx.accounts.pool.data.reserve_b eff = ok (some out) ∧
      mo.val ≤ out.val ∧
      ctx.accounts.pool.data.reserve_a.checked_add amt = some ra' ∧
      ctx.accounts.pool.data.reserve_b.checked_sub out = some rb' ∧
      ctx'.accounts.pool.data =
        { ctx.accounts.pool.data with reserve_a := ra', reserve_b := rb', locked := false } ∧
      -- input leg: user's token A account → vault A, amount_in, signed by the user (no seeds)
      (ctx.accounts.pool.data.token_program_a = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_a.info
          ctx.accounts.user_token_a.info ctx.accounts.mint_a.info ctx.accounts.vault_a.info
          ctx.accounts.user.info amt ctx.accounts.mint_a.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.pool.data.token_program_a ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_a.info
          ctx.accounts.user_token_a.info ctx.accounts.mint_a.info ctx.accounts.vault_a.info
          ctx.accounts.user.info amt ctx.accounts.mint_a.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ())) ∧
      -- output leg: vault B → user's token B account, amount_out, signed by the pool PDA
      (ctx.accounts.pool.data.token_program_b = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_b.info
          ctx.accounts.vault_b.info ctx.accounts.mint_b.info ctx.accounts.user_token_b.info
          ctx.accounts.pool.info out ctx.accounts.mint_b.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.pool.data.token_program_b ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_b.info
          ctx.accounts.vault_b.info ctx.accounts.mint_b.info ctx.accounts.user_token_b.info
          ctx.accounts.pool.info out ctx.accounts.mint_b.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) = ok (.Ok ())) ∧
      ctx'.accounts.pool.info = ctx.accounts.pool.info ∧
      ctx'.remaining_accounts = ctx.remaining_accounts := by
  unfold instructions.swap_sol_pool.handler at h
  cases hv1 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r1 =>
  cases r1 with
  | Err e => amm_simp
  | Ok u1 =>
  cases u1
  amm_simp
  cases hv2 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r2 =>
  cases r2 with
  | Err e => amm_simp
  | Ok u2 =>
  cases u2
  by_cases ha : 0 < amt.val
  swap; · amm_simp
  amm_simp
  cases he : helpers.math.calculate_effective_input amt ctx.accounts.pool.data.lp_fee_bps with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | none => amm_simp
  | some eff =>
  amm_simp
  cases hc1 : helpers.math.check_effective_input_nonzero amt eff with
  | vis i k => amm_simp
  | div => amm_simp
  | ret b1 =>
  by_cases hb1 : b1 = true
  swap; · amm_simp
  amm_simp
  cases ho : helpers.math.calculate_swap_output ctx.accounts.pool.data.reserve_a
      ctx.accounts.pool.data.reserve_b eff with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | none => amm_simp
  | some out =>
  amm_simp
  cases hc2 : helpers.math.check_swap_output_nonzero eff out with
  | vis i k => amm_simp
  | div => amm_simp
  | ret b2 =>
  by_cases hb2 : b2 = true
  swap; · amm_simp
  by_cases hmo : mo.val ≤ out.val
  swap; · amm_simp
  amm_simp
  cases ht : fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from eff with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | Err e => amm_simp
  | Ok e64 =>
  amm_simp
  cases hs : amt.checked_sub e64 with
  | none => amm_simp
  | some fee =>
  amm_simp
  cases hadd : ctx.accounts.pool.data.reserve_a.checked_add amt with
  | none => amm_simp
  | some ra' =>
  amm_simp
  cases hsub : ctx.accounts.pool.data.reserve_b.checked_sub out with
  | none => amm_simp
  | some rb' =>
  amm_simp
  cases hk : helpers.math.verify_k_invariant ctx.accounts.pool.data.reserve_a
      ctx.accounts.pool.data.reserve_b ra' rb' with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | none => amm_simp
  | some kv =>
  by_cases hkv : kv = true
  swap; · amm_simp
  amm_simp
  refine ⟨eff, out, ra', rb', ha, rfl, rfl, rfl, ho, hmo, rfl, hsub, ?_⟩
  swap_in_leg ctx.accounts.pool.data.token_program_a, ctx.accounts.token_program_a,
    ctx.accounts.user_token_a, ctx.accounts.mint_a, ctx.accounts.vault_a,
    ctx.accounts.pool.data.token_program_b, ctx.accounts.token_program_b, ctx.accounts.vault_b,
    ctx.accounts.mint_b, ctx.accounts.user_token_b
theorem swap_ok_inv_btoa (ctx ctx' : SwapCtx) (amt mo : U64)
    (h : instructions.swap_sol_pool.handler ctx amt .BtoA mo = ok (.Ok (), ctx')) :
    ∃ eff out rb' ra',
      0 < amt.val ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info = ok (.Ok ()) ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info = ok (.Ok ()) ∧
      helpers.math.calculate_effective_input amt ctx.accounts.pool.data.lp_fee_bps = ok (some eff) ∧
      helpers.math.calculate_swap_output ctx.accounts.pool.data.reserve_b
        ctx.accounts.pool.data.reserve_a eff = ok (some out) ∧
      mo.val ≤ out.val ∧
      ctx.accounts.pool.data.reserve_b.checked_add amt = some rb' ∧
      ctx.accounts.pool.data.reserve_a.checked_sub out = some ra' ∧
      ctx'.accounts.pool.data =
        { ctx.accounts.pool.data with reserve_b := rb', reserve_a := ra', locked := false } ∧
      -- input leg: user's token B account → vault B, amount_in, signed by the user (no seeds)
      (ctx.accounts.pool.data.token_program_b = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_b.info
          ctx.accounts.user_token_b.info ctx.accounts.mint_b.info ctx.accounts.vault_b.info
          ctx.accounts.user.info amt ctx.accounts.mint_b.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.pool.data.token_program_b ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_b.info
          ctx.accounts.user_token_b.info ctx.accounts.mint_b.info ctx.accounts.vault_b.info
          ctx.accounts.user.info amt ctx.accounts.mint_b.decimals
          (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ())) ∧
      -- output leg: vault A → user's token A account, amount_out, signed by the pool PDA
      (ctx.accounts.pool.data.token_program_a = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_a.info
          ctx.accounts.vault_a.info ctx.accounts.mint_a.info ctx.accounts.user_token_a.info
          ctx.accounts.pool.info out ctx.accounts.mint_a.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.pool.data.token_program_a ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_a.info
          ctx.accounts.vault_a.info ctx.accounts.mint_a.info ctx.accounts.user_token_a.info
          ctx.accounts.pool.info out ctx.accounts.mint_a.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) = ok (.Ok ())) ∧
      ctx'.accounts.pool.info = ctx.accounts.pool.info ∧
      ctx'.remaining_accounts = ctx.remaining_accounts := by
  unfold instructions.swap_sol_pool.handler at h
  cases hv1 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r1 =>
  cases r1 with
  | Err e => amm_simp
  | Ok u1 =>
  cases u1
  amm_simp
  cases hv2 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r2 =>
  cases r2 with
  | Err e => amm_simp
  | Ok u2 =>
  cases u2
  by_cases ha : 0 < amt.val
  swap; · amm_simp
  amm_simp
  cases he : helpers.math.calculate_effective_input amt ctx.accounts.pool.data.lp_fee_bps with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | none => amm_simp
  | some eff =>
  amm_simp
  cases hc1 : helpers.math.check_effective_input_nonzero amt eff with
  | vis i k => amm_simp
  | div => amm_simp
  | ret b1 =>
  by_cases hb1 : b1 = true
  swap; · amm_simp
  amm_simp
  cases ho : helpers.math.calculate_swap_output ctx.accounts.pool.data.reserve_b
      ctx.accounts.pool.data.reserve_a eff with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | none => amm_simp
  | some out =>
  amm_simp
  cases hc2 : helpers.math.check_swap_output_nonzero eff out with
  | vis i k => amm_simp
  | div => amm_simp
  | ret b2 =>
  by_cases hb2 : b2 = true
  swap; · amm_simp
  by_cases hmo : mo.val ≤ out.val
  swap; · amm_simp
  amm_simp
  cases ht : fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from eff with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | Err e => amm_simp
  | Ok e64 =>
  amm_simp
  cases hs : amt.checked_sub e64 with
  | none => amm_simp
  | some fee =>
  amm_simp
  cases hadd : ctx.accounts.pool.data.reserve_b.checked_add amt with
  | none => amm_simp
  | some rb' =>
  amm_simp
  cases hsub : ctx.accounts.pool.data.reserve_a.checked_sub out with
  | none => amm_simp
  | some ra' =>
  amm_simp
  cases hk : helpers.math.verify_k_invariant ctx.accounts.pool.data.reserve_b
      ctx.accounts.pool.data.reserve_a rb' ra' with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r => cases r with
  | none => amm_simp
  | some kv =>
  by_cases hkv : kv = true
  swap; · amm_simp
  amm_simp
  refine ⟨eff, out, rb', ra', ha, rfl, rfl, rfl, ho, hmo, rfl, hsub, ?_⟩
  swap_in_leg ctx.accounts.pool.data.token_program_b, ctx.accounts.token_program_b,
    ctx.accounts.user_token_b, ctx.accounts.mint_b, ctx.accounts.vault_b,
    ctx.accounts.pool.data.token_program_a, ctx.accounts.token_program_a, ctx.accounts.vault_a,
    ctx.accounts.mint_a, ctx.accounts.user_token_a

/-! ## `add_liquidity_double_sided` -/

abbrev AddCtx := anchor_lang.Context instructions.add_liquidity_double_sided.AddLiquidityDoubleSided
  instructions.add_liquidity_double_sided.AddLiquidityDoubleSidedBumps

set_option hygiene false in
macro "add_clock" : tactic => `(tactic| (
  cases hclk : anchor_lang.Clock.get with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok c => amm_simp; subst h; simp [hta, htb]))

set_option hygiene false in
macro "add_leg2" tpk:term "," tp:term "," mint:term "," vault:term : tactic => `(tactic| (
  by_cases htb : $tpk = T22ID
  · amm_simp
    cases hxb : helpers.transfers.transfer_t22_checked ($tp).info ctx.accounts.caller_quote.info
        ($mint).info ($vault).info ctx.accounts.wallet.info q ($mint).decimals
        (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; add_clock
  · amm_simp
    cases hxb : helpers.transfers.transfer_spl ($tp).info ctx.accounts.caller_quote.info
        ($mint).info ($vault).info ctx.accounts.wallet.info q ($mint).decimals
        (Std.Array.empty (Slice (Slice U8))).to_slice with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; add_clock))

set_option hygiene false in
macro "add_legs" tpk:term "," tp:term "," mint:term "," vault:term ","
    qtpk:term "," qtp:term "," qmint:term "," qvault:term : tactic => `(tactic| (
  by_cases hta : $tpk = T22ID
  · amm_simp
    cases hxa : helpers.transfers.transfer_t22_checked ($tp).info ctx.accounts.caller_faction.info
        ($mint).info ($vault).info ctx.accounts.wallet.info fa ($mint).decimals
        (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; add_leg2 $qtpk, $qtp, $qmint, $qvault
  · amm_simp
    cases hxa : helpers.transfers.transfer_spl ($tp).info ctx.accounts.caller_faction.info
        ($mint).info ($vault).info ctx.accounts.wallet.info fa ($mint).decimals
        (Std.Array.empty (Slice (Slice U8))).to_slice with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; add_leg2 $qtpk, $qtp, $qmint, $qvault))

set_option hygiene false in
/- One orientation of `add_liquidity_double_sided` after `faction_side_is_a`: `fmint`/`qmint` are
   the pool's faction/quote mints, `rf`/`rq` the faction/quote reserves. -/
macro "add_orient" fia:term "," wp:term "," fmint:term "," qmint:term "," rq:term "," rf:term ","
    addA:term "," addB:term "," legs:tactic : tactic => `(tactic| (
  amm_simp
  by_cases hcf : ctx.accounts.caller_faction.mint = $fmint
  swap; · amm_simp
  by_cases hcq : ctx.accounts.caller_quote.mint = $qmint
  swap; · amm_simp
  amm_simp
  cases hq : instructions.add_liquidity_double_sided.compute_quote_side fa $rq $rf mq with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok q =>
  amm_simp
  cases hra : ctx.accounts.pool.data.reserve_a.checked_add $addA with
  | none => amm_simp
  | some ra' =>
  amm_simp
  cases hrb : ctx.accounts.pool.data.reserve_b.checked_add $addB with
  | none => amm_simp
  | some rb' =>
  amm_simp
  obtain ⟨rx, hex, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  cases rx with
  | Err e => amm_simp
  | Ok u =>
  cases u
  amm_simp
  refine ⟨ep, db, sl, cfg, rest, $fia, q, ra', rb', by pick hep, by pick how, by pick hdb,
    by pick hix, by pick hds, $wp, hfa, by pick hv1, by pick hv2, by pick hfs, by simpa using hcf,
    by simpa using hcq, by simpa using hq, by simp [hra, hrb], ?_⟩
  (simp only [ite_true, ite_false, Bool.false_eq_true])
  $legs:tactic))

set_option hygiene false in
macro "add_body" wp:term : tactic => `(tactic| (
  by_cases hfa : 0 < fa.val
  swap; · amm_simp
  amm_simp
  cases hv1 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok u =>
  cases u
  amm_simp
  cases hv2 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok u =>
  cases u
  amm_simp
  cases hfs : instructions.add_liquidity_double_sided.faction_side_is_a ctx.accounts.pool.data.mint_a
      ctx.accounts.pool.data.mint_b with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok fia =>
  cases fia
  · add_orient false, $wp, ctx.accounts.pool.data.mint_b, ctx.accounts.pool.data.mint_a,
      ctx.accounts.pool.data.reserve_a, ctx.accounts.pool.data.reserve_b, q, fa,
      (add_legs ctx.accounts.pool.data.token_program_b, ctx.accounts.token_program_b,
        ctx.accounts.mint_b, ctx.accounts.vault_b, ctx.accounts.pool.data.token_program_a,
        ctx.accounts.token_program_a, ctx.accounts.mint_a, ctx.accounts.vault_a)
  · add_orient true, $wp, ctx.accounts.pool.data.mint_a, ctx.accounts.pool.data.mint_b,
      ctx.accounts.pool.data.reserve_b, ctx.accounts.pool.data.reserve_a, fa, q,
      (add_legs ctx.accounts.pool.data.token_program_a, ctx.accounts.token_program_a,
        ctx.accounts.mint_a, ctx.accounts.vault_a, ctx.accounts.pool.data.token_program_b,
        ctx.accounts.token_program_b, ctx.accounts.mint_b, ctx.accounts.vault_b)))

theorem add_ok_inv (ctx ctx' : AddCtx) (fa mq : U64)
    (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx')) :
    ∃ ep db sl cfg rest fia q ra' rb',
      -- the ArbConfig read: owner = the Epoch program, then the deserialised config
      constants.epoch_program_id = ok ep ∧ ctx.accounts.arb_config.owner = ep ∧
      ctx.accounts.arb_config.try_borrow_data = ok db ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) db.r () = ok sl ∧
      anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
        state.arb_config_reader.ArbConfig sl = ok (.Ok cfg, rest) ∧
      -- only the two arb wallets may add
      (ctx.accounts.wallet.info.key = cfg.wallet_a ∨ ctx.accounts.wallet.info.key = cfg.wallet_b) ∧
      0 < fa.val ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info = ok (.Ok ()) ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info = ok (.Ok ()) ∧
      instructions.add_liquidity_double_sided.faction_side_is_a ctx.accounts.pool.data.mint_a
        ctx.accounts.pool.data.mint_b = ok (.Ok fia) ∧
      ctx.accounts.caller_faction.mint =
        (if fia then ctx.accounts.pool.data.mint_a else ctx.accounts.pool.data.mint_b) ∧
      ctx.accounts.caller_quote.mint =
        (if fia then ctx.accounts.pool.data.mint_b else ctx.accounts.pool.data.mint_a) ∧
      instructions.add_liquidity_double_sided.compute_quote_side fa
        (if fia then ctx.accounts.pool.data.reserve_b else ctx.accounts.pool.data.reserve_a)
        (if fia then ctx.accounts.pool.data.reserve_a else ctx.accounts.pool.data.reserve_b)
        mq = ok (.Ok q) ∧
      (if fia then ctx.accounts.pool.data.reserve_a.checked_add fa = some ra' ∧
          ctx.accounts.pool.data.reserve_b.checked_add q = some rb'
        else ctx.accounts.pool.data.reserve_a.checked_add q = some ra' ∧
          ctx.accounts.pool.data.reserve_b.checked_add fa = some rb') ∧
      ctx'.accounts.pool.data =
        { ctx.accounts.pool.data with reserve_a := ra', reserve_b := rb', locked := false } ∧
      -- faction leg: caller's faction account → the faction vault, faction_amount, signed by the
      -- wallet (no seeds)
      ((if fia then ctx.accounts.pool.data.token_program_a
          else ctx.accounts.pool.data.token_program_b) = T22ID →
        helpers.transfers.transfer_t22_checked
          (if fia then ctx.accounts.token_program_a.info else ctx.accounts.token_program_b.info)
          ctx.accounts.caller_faction.info
          (if fia then ctx.accounts.mint_a.info else ctx.accounts.mint_b.info)
          (if fia then ctx.accounts.vault_a.info else ctx.accounts.vault_b.info)
          ctx.accounts.wallet.info fa
          (if fia then ctx.accounts.mint_a.decimals else ctx.accounts.mint_b.decimals)
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts = ok (.Ok ())) ∧
      ((if fia then ctx.accounts.pool.data.token_program_a
          else ctx.accounts.pool.data.token_program_b) ≠ T22ID →
        helpers.transfers.transfer_spl
          (if fia then ctx.accounts.token_program_a.info else ctx.accounts.token_program_b.info)
          ctx.accounts.caller_faction.info
          (if fia then ctx.accounts.mint_a.info else ctx.accounts.mint_b.info)
          (if fia then ctx.accounts.vault_a.info else ctx.accounts.vault_b.info)
          ctx.accounts.wallet.info fa
          (if fia then ctx.accounts.mint_a.decimals else ctx.accounts.mint_b.decimals)
          (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ())) ∧
      -- quote leg: caller's quote account → the quote vault, the computed quote amount
      ((if fia then ctx.accounts.pool.data.token_program_b
          else ctx.accounts.pool.data.token_program_a) = T22ID →
        helpers.transfers.transfer_t22_checked
          (if fia then ctx.accounts.token_program_b.info else ctx.accounts.token_program_a.info)
          ctx.accounts.caller_quote.info
          (if fia then ctx.accounts.mint_b.info else ctx.accounts.mint_a.info)
          (if fia then ctx.accounts.vault_b.info else ctx.accounts.vault_a.info)
          ctx.accounts.wallet.info q
          (if fia then ctx.accounts.mint_b.decimals else ctx.accounts.mint_a.decimals)
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts = ok (.Ok ())) ∧
      ((if fia then ctx.accounts.pool.data.token_program_b
          else ctx.accounts.pool.data.token_program_a) ≠ T22ID →
        helpers.transfers.transfer_spl
          (if fia then ctx.accounts.token_program_b.info else ctx.accounts.token_program_a.info)
          ctx.accounts.caller_quote.info
          (if fia then ctx.accounts.mint_b.info else ctx.accounts.mint_a.info)
          (if fia then ctx.accounts.vault_b.info else ctx.accounts.vault_a.info)
          ctx.accounts.wallet.info q
          (if fia then ctx.accounts.mint_b.decimals else ctx.accounts.mint_a.decimals)
          (Std.Array.empty (Slice (Slice U8))).to_slice = ok (.Ok ())) ∧
      ctx'.accounts.pool.info = ctx.accounts.pool.info ∧
      ctx'.remaining_accounts = ctx.remaining_accounts := by
  unfold instructions.add_liquidity_double_sided.handler at h
  cases hep : constants.epoch_program_id with
  | vis i k => amm_simp
  | div => amm_simp
  | ret ep =>
  by_cases how : ctx.accounts.arb_config.owner = ep
  swap; · amm_simp
  amm_simp
  cases hdb : ctx.accounts.arb_config.try_borrow_data with
  | vis i k => amm_simp
  | div => amm_simp
  | ret db =>
  amm_simp
  cases hix : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) db.r () with
  | vis i k => amm_simp
  | div => amm_simp
  | ret sl =>
  amm_simp
  cases hds : anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
      state.arb_config_reader.ArbConfig sl with
  | vis i k => amm_simp
  | div => amm_simp
  | ret rr =>
  obtain ⟨rc, rest⟩ := rr
  cases rc with
  | Err e => amm_simp
  | Ok cfg =>
  amm_simp
  by_cases hwa : ctx.accounts.wallet.info.key = cfg.wallet_a
  · add_body (Or.inl hwa)
  · by_cases hwb : ctx.accounts.wallet.info.key = cfg.wallet_b
    swap; · amm_simp
    add_body (Or.inr hwb)

/-! ## `remove_liquidity_double_sided` -/

theorem compute_remove_ok (ra rb : U64) (sh : U16) (x y : U64)
    (h : instructions.remove_liquidity_double_sided.compute_remove_amounts ra rb sh =
      ok (.Ok (x, y))) :
    1 ≤ sh.val ∧ sh.val ≤ 9999 ∧
    x.val = ra.val * sh.val / 10000 ∧ y.val = rb.val * sh.val / 10000 ∧
    0 < x.val ∧ 0 < y.val ∧ x.val ≤ ra.val ∧ y.val ≤ rb.val ∧
    1000 ≤ ra.val - x.val ∧ 1000 ≤ rb.val - y.val := by
  unfold instructions.remove_liquidity_double_sided.compute_remove_amounts at h
  amm_simp
  by_cases hs : 1 ≤ sh.val ∧ sh.val ≤ 9999
  swap
  · by_cases h1 : 1 ≤ sh.val
    · have h2 : ¬ sh.val ≤ 9999 := by omega
      simp [h1, h2] at h
    · simp [h1] at h
  obtain ⟨hs1, hs2⟩ := hs
  amm_simp
  have cA := U64.cast_U128_val_eq ra; have cB := U64.cast_U128_val_eq rb
  have cS : (UScalar.cast UScalarTy.U128 sh).val = sh.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := sh.hmax
    simp [UScalarTy.numBits] at this ⊢; omega
  have hra := ra.hmax; have hrb := rb.hmax; have hsh := sh.hmax
  simp only [UScalarTy.numBits] at hra hrb hsh
  obtain ⟨m1, hm1, hm1v⟩ := FffProofs.U128.checked_mul_of_le (UScalar.cast UScalarTy.U128 ra)
    (UScalar.cast UScalarTy.U128 sh) (by rw [cA, cS]; have := Nat.mul_lt_mul'' hra hsh; rw [U128.max_eq]; norm_num at this ⊢; omega)
  obtain ⟨d1, hd1, hd1v⟩ := FffProofs.U128.checked_div_of_ne m1 10000#u128 (by simp)
  obtain ⟨m2, hm2, hm2v⟩ := FffProofs.U128.checked_mul_of_le (UScalar.cast UScalarTy.U128 rb)
    (UScalar.cast UScalarTy.U128 sh) (by rw [cB, cS]; have := Nat.mul_lt_mul'' hrb hsh; rw [U128.max_eq]; norm_num at this ⊢; omega)
  obtain ⟨d2, hd2, hd2v⟩ := FffProofs.U128.checked_div_of_ne m2 10000#u128 (by simp)
  simp only [hm1, hd1, hm2, hd2] at h
  amm_simp
  cases ht1 : fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from d1 with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok v1 =>
  amm_simp
  cases ht2 : fff_amm.U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from d2 with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok v2 =>
  amm_simp
  by_cases p1 : 0 < v1.val
  swap; · amm_simp
  by_cases p2 : 0 < v2.val
  swap; · amm_simp
  amm_simp
  cases hs1' : U64.checked_sub ra v1 with
  | none => amm_simp
  | some w1 =>
  cases hs2' : U64.checked_sub rb v2 with
  | none => amm_simp
  | some w2 =>
  by_cases f1 : 1000 ≤ w1.val
  swap; · amm_simp
  by_cases f2 : 1000 ≤ w2.val
  swap; · amm_simp
  amm_simp
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hle1, hw1⟩ := U64.checked_sub_some _ _ _ hs1'
  obtain ⟨hle2, hw2⟩ := U64.checked_sub_some _ _ _ hs2'
  obtain ⟨hv1, -⟩ := try_from_ok d1 _ ht1
  obtain ⟨hv2, -⟩ := try_from_ok d2 _ ht2
  rw [hd1v, hm1v, cA, cS] at hv1
  rw [hd2v, hm2v, cB, cS] at hv2
  refine ⟨hs1, hs2, hv1, hv2, p1, p2, hle1, hle2, by omega, by omega⟩

abbrev RemoveCtx := anchor_lang.Context
  instructions.remove_liquidity_double_sided.RemoveLiquidityDoubleSided
  instructions.remove_liquidity_double_sided.RemoveLiquidityDoubleSidedBumps

set_option hygiene false in
macro "rm_final" : tactic => `(tactic| (amm_simp; subst h; simp [hta, htb]))

set_option hygiene false in
macro "rm_leg_b" : tactic => `(tactic| (
  by_cases htb : ctx.accounts.pool.data.token_program_b = T22ID
  · amm_simp
    cases hxb : helpers.transfers.transfer_t22_checked ctx.accounts.token_program_b.info
        ctx.accounts.vault_b.info ctx.accounts.mint_b.info ctx.accounts.destination_b.info
        ctx.accounts.pool.info y ctx.accounts.mint_b.decimals (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump)
        ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; rm_final
  · amm_simp
    cases hxb : helpers.transfers.transfer_spl ctx.accounts.token_program_b.info
        ctx.accounts.vault_b.info ctx.accounts.mint_b.info ctx.accounts.destination_b.info
        ctx.accounts.pool.info y ctx.accounts.mint_b.decimals (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; rm_final))

set_option hygiene false in
macro "rm_body" dp:term : tactic => `(tactic| (
  amm_simp
  cases hc : instructions.remove_liquidity_double_sided.compute_remove_amounts
      ctx.accounts.pool.data.reserve_a ctx.accounts.pool.data.reserve_b sh with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok xy =>
  obtain ⟨x, y⟩ := xy
  amm_simp
  cases hsa : U64.checked_sub ctx.accounts.pool.data.reserve_a x with
  | none => amm_simp
  | some ra' =>
  amm_simp
  cases hsb : U64.checked_sub ctx.accounts.pool.data.reserve_b y with
  | none => amm_simp
  | some rb' =>
  amm_simp
  obtain ⟨rx, hex, h⟩ := (bind_eq_ok_iff _ _ _).1 h
  cases rx with
  | Err e => amm_simp
  | Ok u =>
  cases u
  amm_simp
  refine ⟨ep, db, sl, cfg, rest, x, y, ra', rb', by pick hv1, by pick hv2, hs1, hs2, by pick hep,
    by pick how, by pick hdb, by pick hix, by pick hds, hau, $dp, by pick hc, by pick hsa,
    by pick hsb, ?_⟩
  by_cases hta : ctx.accounts.pool.data.token_program_a = T22ID
  · amm_simp
    cases hxa : helpers.transfers.transfer_t22_checked ctx.accounts.token_program_a.info
        ctx.accounts.vault_a.info ctx.accounts.mint_a.info ctx.accounts.destination_a.info
        ctx.accounts.pool.info x ctx.accounts.mint_a.decimals (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump)
        ctx.remaining_accounts with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; rm_leg_b
  · amm_simp
    cases hxa : helpers.transfers.transfer_spl ctx.accounts.token_program_a.info
        ctx.accounts.vault_a.info ctx.accounts.mint_a.info ctx.accounts.destination_a.info
        ctx.accounts.pool.info x ctx.accounts.mint_a.decimals (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) with
    | vis i k => amm_simp
    | div => amm_simp
    | ret r =>
    cases r with
    | Err e => amm_simp
    | Ok u => cases u; amm_simp; rm_leg_b))

theorem remove_ok_inv (ctx ctx' : RemoveCtx) (sh : U16)
    (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx')) :
    ∃ ep db sl cfg rest x y ra' rb',
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info = ok (.Ok ()) ∧
      helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info = ok (.Ok ()) ∧
      1 ≤ sh.val ∧ sh.val ≤ 9999 ∧
      -- the ArbConfig read: owner = the Epoch program, then the deserialised config
      constants.epoch_program_id = ok ep ∧ ctx.accounts.arb_config.owner = ep ∧
      ctx.accounts.arb_config.try_borrow_data = ok db ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) db.r () = ok sl ∧
      anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
        state.arb_config_reader.ArbConfig sl = ok (.Ok cfg, rest) ∧
      -- only the config authority may remove, and only to one of three owners
      ctx.accounts.authority.info.key = cfg.authority ∧
      (ctx.accounts.destination_owner.key = cfg.wallet_a ∨
        ctx.accounts.destination_owner.key = cfg.wallet_b ∨
        ctx.accounts.destination_owner.key = cfg.authority) ∧
      instructions.remove_liquidity_double_sided.compute_remove_amounts
        ctx.accounts.pool.data.reserve_a ctx.accounts.pool.data.reserve_b sh = ok (.Ok (x, y)) ∧
      U64.checked_sub ctx.accounts.pool.data.reserve_a x = some ra' ∧
      U64.checked_sub ctx.accounts.pool.data.reserve_b y = some rb' ∧
      ctx'.accounts.pool.data =
        { ctx.accounts.pool.data with reserve_a := ra', reserve_b := rb', locked := false } ∧
      -- leg A: vault A → destination A, amount_a, signed by the pool PDA
      (ctx.accounts.pool.data.token_program_a = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_a.info
          ctx.accounts.vault_a.info ctx.accounts.mint_a.info ctx.accounts.destination_a.info
          ctx.accounts.pool.info x ctx.accounts.mint_a.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.pool.data.token_program_a ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_a.info
          ctx.accounts.vault_a.info ctx.accounts.mint_a.info ctx.accounts.destination_a.info
          ctx.accounts.pool.info x ctx.accounts.mint_a.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) = ok (.Ok ())) ∧
      -- leg B: vault B → destination B, amount_b, signed by the pool PDA
      (ctx.accounts.pool.data.token_program_b = T22ID →
        helpers.transfers.transfer_t22_checked ctx.accounts.token_program_b.info
          ctx.accounts.vault_b.info ctx.accounts.mint_b.info ctx.accounts.destination_b.info
          ctx.accounts.pool.info y ctx.accounts.mint_b.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts = ok (.Ok ())) ∧
      (ctx.accounts.pool.data.token_program_b ≠ T22ID →
        helpers.transfers.transfer_spl ctx.accounts.token_program_b.info
          ctx.accounts.vault_b.info ctx.accounts.mint_b.info ctx.accounts.destination_b.info
          ctx.accounts.pool.info y ctx.accounts.mint_b.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) = ok (.Ok ())) ∧
      ctx'.accounts.pool.info = ctx.accounts.pool.info ∧
      ctx'.remaining_accounts = ctx.remaining_accounts := by
  unfold instructions.remove_liquidity_double_sided.handler at h
  cases hv1 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_a.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok u =>
  cases u
  amm_simp
  cases hv2 : helpers.mint_policy.validate_amount_preserving_mint ctx.accounts.mint_b.info with
  | vis i k => amm_simp
  | div => amm_simp
  | ret r =>
  cases r with
  | Err e => amm_simp
  | Ok u =>
  cases u
  amm_simp
  by_cases hs1 : 1 ≤ sh.val
  swap; · simp [hs1] at h
  by_cases hs2 : sh.val ≤ 9999
  swap; · simp [hs1, hs2] at h
  simp [hs1, hs2] at h
  cases hep : constants.epoch_program_id with
  | vis i k => amm_simp
  | div => amm_simp
  | ret ep =>
  by_cases how : ctx.accounts.arb_config.owner = ep
  swap; · amm_simp
  amm_simp
  cases hdb : ctx.accounts.arb_config.try_borrow_data with
  | vis i k => amm_simp
  | div => amm_simp
  | ret db =>
  amm_simp
  cases hix : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) db.r () with
  | vis i k => amm_simp
  | div => amm_simp
  | ret sl =>
  amm_simp
  cases hds : anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
      state.arb_config_reader.ArbConfig sl with
  | vis i k => amm_simp
  | div => amm_simp
  | ret rr =>
  obtain ⟨rc, rest⟩ := rr
  cases rc with
  | Err e => amm_simp
  | Ok cfg =>
  amm_simp
  by_cases hau : ctx.accounts.authority.info.key = cfg.authority
  swap; · amm_simp
  by_cases hd1 : ctx.accounts.destination_owner.key = cfg.wallet_a
  · rm_body (Or.inl hd1)
  by_cases hd2 : ctx.accounts.destination_owner.key = cfg.wallet_b
  · rm_body (Or.inr (Or.inl hd2))
  by_cases hd3 : ctx.accounts.destination_owner.key = cfg.authority
  · rm_body (Or.inr (Or.inr hd3))
  amm_simp

end FffProofs.Amm
