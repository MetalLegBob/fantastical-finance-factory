/- Non-vacuity for the AMM handler theorems: concrete contexts on which each live handler
   returns `Ok`, given only that the opaque calls (mint-policy check, token CPIs, `Clock::get`,
   `exit`, the ArbConfig read, the Pubkey ordering) succeed, the same convention as the staking
   witnesses. Then one concrete run init → swap → add → remove, so the hypotheses of
   `reserves_pos_forever` are satisfiable by a real multi-step run. -/
import FffProofs.AmmReserves
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm.Witness
open FffProofs.Amm

/-- SPL Token's id, as fill A10 spells it. -/
def SPL_ID : anchor_lang.Pubkey := Array.make 32#usize [6#u8, 221#u8, 246#u8, 225#u8, 215#u8, 101#u8,
  161#u8, 147#u8, 217#u8, 203#u8, 225#u8, 70#u8, 206#u8, 235#u8, 121#u8, 172#u8, 28#u8, 180#u8,
  133#u8, 237#u8, 95#u8, 91#u8, 55#u8, 145#u8, 58#u8, 140#u8, 245#u8, 133#u8, 126#u8, 255#u8, 0#u8,
  169#u8]
theorem spl_id_eq : anchor_spl.token.ID = ok SPL_ID := rfl

def KQ : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 5#u8)   -- quote mint
def KP : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 3#u8)   -- pool PDA
def KU : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 4#u8)   -- users / wallets
def KV : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 2#u8)   -- vaults etc.

theorem pk_ne (a b : List U8) (ha : a.length = 32) (hb : b.length = 32) (h : a ≠ b) :
    (Array.make 32#usize a ha : anchor_lang.Pubkey) ≠ Array.make 32#usize b hb := by
  intro e; apply h; have := congrArg (fun x : Aeneas.Std.Array U8 32#usize => x.val) e
  simpa [Array.make] using this

theorem crime_ne_kq : CRIME ≠ KQ := pk_ne _ _ _ _ (by decide)
theorem kq_ne_crime : KQ ≠ CRIME := pk_ne _ _ _ _ (by decide)
theorem kq_ne_fraud : KQ ≠ FRAUD := pk_ne _ _ _ _ (by decide)
theorem ku_ne_kv : KU ≠ KV := pk_ne _ _ _ _ (by decide)
theorem spl_ne_t22 : SPL_ID ≠ T22ID := pk_ne _ _ _ _ (by decide)

theorem max_lp_fee_val : constants.MAX_LP_FEE_BPS.val = 500 := by
  with_unfolding_all rfl

def ai (k : anchor_lang.Pubkey) : anchor_lang.AccountInfoData := ⟨k, 0#u64, true, true, k⟩
def sgn (k : anchor_lang.Pubkey) : anchor_lang.SignerData := ⟨ai k⟩
def tok (m : anchor_lang.Pubkey) (k : anchor_lang.Pubkey) :
    anchor_spl.token_interface.TokenAccountAccount := ⟨m, KU, 0#u64, ai k⟩
def tpSpl : anchor_lang.accounts_regionfree.InterfaceData anchor_spl.token_interface.TokenInterface :=
  ⟨(), ai SPL_ID, SPL_ID⟩
def mintA : anchor_spl.token_interface.MintAccount := ⟨6#u8, ai CRIME⟩
def mintB : anchor_spl.token_interface.MintAccount := ⟨6#u8, ai KQ⟩

/-- The pool account's record before `initialize_pool` (Anchor `init` zeroes it). -/
def pool0 : state.pool.PoolState :=
  { pool_type := .MixedPool, mint_a := KV, mint_b := KV, vault_a := KV, vault_b := KV,
    reserve_a := 0#u64, reserve_b := 0#u64, lp_fee_bps := 0#u16, initialized := false,
    locked := false, bump := 0#u8, vault_a_bump := 0#u8, vault_b_bump := 0#u8,
    token_program_a := KV, token_program_b := KV }

def initCtx : InitCtx :=
  { program_id := KV,
    accounts := {
      payer := sgn KU
      admin_config := ⟨⟨KU, 0#u8⟩, ai KV, ()⟩
      admin := sgn KU
      pool := ⟨pool0, ai KP, ()⟩, vault_a := tok CRIME KV, vault_b := tok KQ KV, mint_a := mintA,
      mint_b := mintB, source_a := tok CRIME KU, source_b := tok KQ KU, token_program_a := tpSpl,
      token_program_b := tpSpl, system_program := ⟨()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

theorem init_reachable
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ())) :
    ∃ ctx', instructions.initialize_pool.handler initCtx 100#u16 1000000#u64 1000000#u64 =
      ok (.Ok (), ctx') := by
  unfold instructions.initialize_pool.handler
  simp [initCtx, mintA, mintB, tpSpl, ai, hcmp, hval, hspl, amm_unfold,
    instructions.initialize_pool.infer_pool_type, spl_id_eq, crime_ne_kq, spl_ne_t22, max_lp_fee_val]

/-! ## A swap on any SPL/SPL pool record with 1_000_000 / 1_000_000 reserves and a 1% fee -/

def swapCtx (p : state.pool.PoolState) : SwapCtx :=
  { program_id := KV,
    accounts := {
      swap_authority := sgn KU
      pool := ⟨p, ai KP, ()⟩
      vault_a := tok CRIME KV
      vault_b := tok KQ KV
      mint_a := mintA
      mint_b := mintB
      user_token_a := tok CRIME KU
      user_token_b := tok KQ KU
      user := sgn KU
      token_program_a := tpSpl
      token_program_b := tpSpl },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

theorem swap_reachable (p : state.pool.PoolState) (hf : p.lp_fee_bps = 100#u16)
    (hta : p.token_program_a = SPL_ID) (htb : p.token_program_b = SPL_ID)
    (hra : 0 < p.reserve_a.val) (hfit : p.reserve_a.val + 10000 ≤ U64.max)
    (hout : p.reserve_a.val + 9900 ≤ p.reserve_b.val * 9900)
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ ctx', instructions.swap_sol_pool.handler (swapCtx p) 10000#u64 .AtoB 0#u64 =
      ok (.Ok (), ctx') := by
  obtain ⟨eff, he, hev⟩ := FffProofs.effective_input_spec 10000#u64 100#u16 (by simp)
  simp at hev
  obtain ⟨out, ho, hov⟩ := FffProofs.swap_output_spec p.reserve_a p.reserve_b eff
    (by rw [hev]; omega) (by rw [hev]; omega)
  rw [hev] at hov
  have hopos : 0 < out.val := by rw [hov]; exact Nat.div_pos hout (by omega)
  obtain ⟨hole, -⟩ := FffProofs.swap_k_never_decreases 10000#u64 p.reserve_a p.reserve_b 100#u16
    eff out he ho
  have heff : eff.val ≤ U64.max := by rw [hev, U64.max_eq]; omega
  have hcast : (UScalar.cast .U64 eff).val = 9900 := by rw [FffProofs.cast_U64_val_of_le eff heff, hev]
  obtain ⟨fee, hs, -⟩ := FffProofs.U64.checked_sub_of_le 10000#u64 (UScalar.cast .U64 eff)
    (by rw [hcast]; simp)
  obtain ⟨ra', hadd, hav⟩ := U64.checked_add_of_le p.reserve_a 10000#u64 (by simpa using hfit)
  obtain ⟨rb', hsub, hbv⟩ := FffProofs.U64.checked_sub_of_le p.reserve_b out hole
  have hk := FffProofs.verify_k_invariant_passes 10000#u64 p.reserve_a p.reserve_b 100#u16 eff out
    ra' rb' he ho hav hbv
  rw [← effective_input_same] at he; rw [← swap_output_same] at ho; rw [← verify_k_same] at hk
  have he0 : eff ≠ 0#u128 := fun h0 => by rw [h0] at hev; simp at hev
  have ho0 : out ≠ 0#u64 := fun h0 => by rw [h0] at hopos; simp at hopos
  unfold instructions.swap_sol_pool.handler
  simp [swapCtx, mintA, mintB, tpSpl, ai, hval, hspl, hclk, amm_unfold, hf, hta, htb, he, ho,
    helpers.math.check_effective_input_nonzero, helpers.math.check_swap_output_nonzero, he0, ho0,
    amm_try_from_eq eff heff, hs, hadd, hsub, hk, spl_ne_t22]

/-! ## Forward specs of the two pure helpers (used only by the witnesses below) -/

theorem quote_spec (fa rq rf mq : U64) (hrf : 0 < rf.val)
    (hpos : 0 < fa.val * rq.val / rf.val) (hle : fa.val * rq.val / rf.val ≤ mq.val) :
    ∃ q : U64, instructions.add_liquidity_double_sided.compute_quote_side fa rq rf mq =
      ok (.Ok q) ∧ q.val = fa.val * rq.val / rf.val := by
  have cF := U64.cast_U128_val_eq fa; have cQ := U64.cast_U128_val_eq rq
  have cR := U64.cast_U128_val_eq rf; have cM := U64.cast_U128_val_eq mq
  have b1 := FffProofs.U64.val_le_max fa; have b2 := FffProofs.U64.val_le_max rq
  have b4 := FffProofs.U64.val_le_max mq
  obtain ⟨m, hm, hmv⟩ := FffProofs.U128.checked_mul_of_le (UScalar.cast .U128 fa)
    (UScalar.cast .U128 rq) (by rw [cF, cQ, U128.max_eq]; nlinarith)
  obtain ⟨d, hd, hdv⟩ := FffProofs.U128.checked_div_of_ne m (UScalar.cast .U128 rf)
    (by rw [cR]; omega)
  rw [hmv, cF, cQ, cR] at hdv
  have hd0 : d ≠ 0#u128 := by
    intro h0; have : d.val = 0 := by rw [h0]; simp
    omega
  have hdle : d.val ≤ mq.val := by rw [hdv]; exact hle
  have hdmax : d.val ≤ U64.max := by rw [hdv, U64.max_eq]; omega
  refine ⟨UScalar.cast .U64 d, ?_, by rw [FffProofs.cast_U64_val_of_le d hdmax, hdv]⟩
  unfold instructions.add_liquidity_double_sided.compute_quote_side
  simp [hm, hd, hd0, hdle, amm_try_from_eq d hdmax, amm_unfold]

theorem remove_spec (ra rb : U64) (sh : U16) (hs1 : 1 ≤ sh.val) (hs2 : sh.val ≤ 9999)
    (hx : 0 < ra.val * sh.val / 10000) (hy : 0 < rb.val * sh.val / 10000)
    (fx : 1000 ≤ ra.val - ra.val * sh.val / 10000) (fy : 1000 ≤ rb.val - rb.val * sh.val / 10000) :
    ∃ x y : U64, instructions.remove_liquidity_double_sided.compute_remove_amounts ra rb sh =
      ok (.Ok (x, y)) ∧ x.val = ra.val * sh.val / 10000 ∧ y.val = rb.val * sh.val / 10000 := by
  have cA := U64.cast_U128_val_eq ra; have cB := U64.cast_U128_val_eq rb
  have cS : (UScalar.cast UScalarTy.U128 sh).val = sh.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; have := sh.hmax
    simp [UScalarTy.numBits] at this ⊢; omega
  have hra := ra.hmax; have hrb := rb.hmax; have hsh := sh.hmax
  simp only [UScalarTy.numBits] at hra hrb hsh
  obtain ⟨m1, hm1, hm1v⟩ := FffProofs.U128.checked_mul_of_le (UScalar.cast UScalarTy.U128 ra)
    (UScalar.cast UScalarTy.U128 sh)
    (by rw [cA, cS]; have := Nat.mul_lt_mul'' hra hsh; rw [U128.max_eq]; norm_num at this ⊢; omega)
  obtain ⟨d1, hd1, hd1v⟩ := FffProofs.U128.checked_div_of_ne m1 10000#u128 (by simp)
  obtain ⟨m2, hm2, hm2v⟩ := FffProofs.U128.checked_mul_of_le (UScalar.cast UScalarTy.U128 rb)
    (UScalar.cast UScalarTy.U128 sh)
    (by rw [cB, cS]; have := Nat.mul_lt_mul'' hrb hsh; rw [U128.max_eq]; norm_num at this ⊢; omega)
  obtain ⟨d2, hd2, hd2v⟩ := FffProofs.U128.checked_div_of_ne m2 10000#u128 (by simp)
  rw [hm1v, cA, cS] at hd1v; rw [hm2v, cB, cS] at hd2v
  simp only [show (10000#u128 : U128).val = 10000 by simp] at hd1v hd2v
  have l1 : d1.val ≤ U64.max := by rw [hd1v, U64.max_eq]; omega
  have l2 : d2.val ≤ U64.max := by rw [hd2v, U64.max_eq]; omega
  have e1 : (UScalar.cast .U64 d1).val = ra.val * sh.val / 10000 := by
    rw [FffProofs.cast_U64_val_of_le d1 l1, hd1v]
  have e2 : (UScalar.cast .U64 d2).val = rb.val * sh.val / 10000 := by
    rw [FffProofs.cast_U64_val_of_le d2 l2, hd2v]
  obtain ⟨w1, hw1, hw1v⟩ := FffProofs.U64.checked_sub_of_le ra (UScalar.cast .U64 d1) (by rw [e1]; omega)
  obtain ⟨w2, hw2, hw2v⟩ := FffProofs.U64.checked_sub_of_le rb (UScalar.cast .U64 d2) (by rw [e2]; omega)
  have p1 : 0 < (UScalar.cast .U64 d1).val := by rw [e1]; exact hx
  have p2 : 0 < (UScalar.cast .U64 d2).val := by rw [e2]; exact hy
  have q1 : 1000 ≤ w1.val := by rw [hw1v, e1]; exact fx
  have q2 : 1000 ≤ w2.val := by rw [hw2v, e2]; exact fy
  refine ⟨UScalar.cast .U64 d1, UScalar.cast .U64 d2, ?_, e1, e2⟩
  unfold instructions.remove_liquidity_double_sided.compute_remove_amounts
  simp [hs1, hs2, hm1, hd1, hm2, hd2, amm_try_from_eq d1 l1, amm_try_from_eq d2 l2, hw1, hw2,
    q1, q2, amm_unfold]
  rw [U64.max_eq] at l1 l2
  have r1 : 0 < d1.val % 18446744073709551616 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have r2 : 0 < d2.val % 18446744073709551616 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp [r1, r2]

/-! ## The ArbConfig the add/remove witnesses read -/

def cfg0 : state.arb_config_reader.ArbConfig :=
  { authority := KU, pending_authority := KU, wallet_a := KU, wallet_b := KV, pause_authority := KU,
    pause_tripwire := KU, pause_slots := 0#u64, epoch_length_slots := 0#u64, bump := 0#u8,
    reserved := Array.make 64#usize (List.replicate 64 0#u8) }

/-- The ArbConfig PDA's account: owned by the Epoch program. -/
def arbInfo : anchor_lang.AccountInfoData := ⟨KV, 0#u64, false, false, EPOCH_ID⟩

theorem faction_crime_kq :
    instructions.add_liquidity_double_sided.faction_side_is_a CRIME KQ = ok (.Ok true) := by
  unfold instructions.add_liquidity_double_sided.faction_side_is_a
  simp [crime_mint_eq, fraud_mint_eq, kq_ne_crime, kq_ne_fraud, amm_unfold]

def addCtx (p : state.pool.PoolState) : AddCtx :=
  { program_id := KV,
    accounts := {
      wallet := sgn KU
      arb_config := arbInfo
      pool := ⟨p, ai KP, ()⟩
      vault_a := tok CRIME KV
      vault_b := tok KQ KV
      mint_a := mintA
      mint_b := mintB
      caller_faction := tok CRIME KU
      caller_quote := tok KQ KU
      token_program_a := tpSpl
      token_program_b := tpSpl },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

/-- Adding 1000 CRIME (+ the quoted amount of the other side) to a CRIME/KQ SPL pool. -/
theorem add_reachable (p : state.pool.PoolState) (hma : p.mint_a = CRIME) (hmb : p.mint_b = KQ)
    (hta : p.token_program_a = SPL_ID) (htb : p.token_program_b = SPL_ID)
    (hra : 0 < p.reserve_a.val) (hq : 0 < 1000 * p.reserve_b.val / p.reserve_a.val)
    (hqle : 1000 * p.reserve_b.val / p.reserve_a.val ≤ 1000000)
    (hfa : p.reserve_a.val + 1000 ≤ U64.max)
    (hfb : p.reserve_b.val + 1000 * p.reserve_b.val / p.reserve_a.val ≤ U64.max)
    (db : anchor_lang.DataBorrow)
    (hdb : ∀ i, anchor_lang.AccountInfoData.try_borrow_data i = ok db)
    (hds : ∀ s, anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
      state.arb_config_reader.ArbConfig s = ok (.Ok cfg0, s))
    (hex : ∀ (a : anchor_lang.accounts_regionfree.Account state.pool.PoolState)
      (k : anchor_lang.Pubkey), anchor_lang.accounts_regionfree.Account.exit a k = ok (.Ok ()))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ ctx', instructions.add_liquidity_double_sided.handler (addCtx p) 1000#u64 1000000#u64 =
      ok (.Ok (), ctx') := by
  obtain ⟨q, hqs, hqv⟩ := quote_spec 1000#u64 p.reserve_b p.reserve_a 1000000#u64 hra
    (by simpa using hq) (by simpa using hqle)
  obtain ⟨ra', hadd, -⟩ := U64.checked_add_of_le p.reserve_a 1000#u64 (by simpa using hfa)
  obtain ⟨rb', hadd2, -⟩ := U64.checked_add_of_le p.reserve_b q (by rw [hqv]; simpa using hfb)
  unfold instructions.add_liquidity_double_sided.handler
  simp [addCtx, arbInfo, mintA, mintB, tpSpl, tok, sgn, ai, epoch_id_eq, hdb, hds, cfg0, hma, hmb,
    faction_crime_kq, hqs, hadd, hadd2, hex, hval, hspl, hclk, hta, htb, spl_ne_t22, amm_unfold,
    alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice]

def removeCtx (p : state.pool.PoolState) : RemoveCtx :=
  { program_id := KV,
    accounts := {
      authority := sgn KU
      arb_config := arbInfo
      pool := ⟨p, ai KP, ()⟩
      vault_a := tok CRIME KV
      vault_b := tok KQ KV
      mint_a := mintA
      mint_b := mintB
      destination_owner := ai KU
      destination_a := tok CRIME KU
      destination_b := tok KQ KU
      token_program_a := tpSpl
      token_program_b := tpSpl
      associated_token_program := ⟨()⟩
      system_program := ⟨()⟩ },
    bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩,
    remaining_accounts := Slice.new _, _p := () }

/-- Removing half (share 5000 bps) of an SPL pool to the config authority's wallet. -/
theorem remove_reachable (p : state.pool.PoolState)
    (hta : p.token_program_a = SPL_ID) (htb : p.token_program_b = SPL_ID)
    (hx : 0 < p.reserve_a.val * 5000 / 10000) (hy : 0 < p.reserve_b.val * 5000 / 10000)
    (fx : 1000 ≤ p.reserve_a.val - p.reserve_a.val * 5000 / 10000)
    (fy : 1000 ≤ p.reserve_b.val - p.reserve_b.val * 5000 / 10000)
    (db : anchor_lang.DataBorrow)
    (hdb : ∀ i, anchor_lang.AccountInfoData.try_borrow_data i = ok db)
    (hds : ∀ s, anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
      state.arb_config_reader.ArbConfig s = ok (.Ok cfg0, s))
    (hex : ∀ (a : anchor_lang.accounts_regionfree.Account state.pool.PoolState)
      (k : anchor_lang.Pubkey), anchor_lang.accounts_regionfree.Account.exit a k = ok (.Ok ()))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ())) :
    ∃ ctx', instructions.remove_liquidity_double_sided.handler (removeCtx p) 5000#u16 =
      ok (.Ok (), ctx') := by
  obtain ⟨x, y, hc, hxv, hyv⟩ := remove_spec p.reserve_a p.reserve_b 5000#u16 (by simp) (by simp)
    (by simpa using hx) (by simpa using hy) (by simpa using fx) (by simpa using fy)
  obtain ⟨ra', hsa, -⟩ := FffProofs.U64.checked_sub_of_le p.reserve_a x (by simp at hxv; omega)
  obtain ⟨rb', hsb, -⟩ := FffProofs.U64.checked_sub_of_le p.reserve_b y (by simp at hyv; omega)
  unfold instructions.remove_liquidity_double_sided.handler
  simp [removeCtx, arbInfo, mintA, mintB, tpSpl, tok, sgn, ai, epoch_id_eq, hdb, hds, cfg0, hc, hsa,
    hsb, hex, hval, hspl, hta, htb, spl_ne_t22, amm_unfold, alloc.vec.Vec.index]

/-! ## One real run: initialize_pool → remove half → add → swap

Every constructor of `AStep` is used, and `reserves_pos_forever`'s hypotheses hold on a real
three-step run (so the theorem is not vacuous). -/

theorem amm_run_not_vacuous
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c))
    (db : anchor_lang.DataBorrow)
    (hdb : ∀ i, anchor_lang.AccountInfoData.try_borrow_data i = ok db)
    (hds : ∀ s, anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
      state.arb_config_reader.ArbConfig s = ok (.Ok cfg0, s))
    (hex : ∀ (a : anchor_lang.accounts_regionfree.Account state.pool.PoolState)
      (k : anchor_lang.Pubkey), anchor_lang.accounts_regionfree.Account.exit a k = ok (.Ok ())) :
    ∃ p0 p1 p2 p3, Initialized p0 ∧ AStep p0 p1 ∧ AStep p1 p2 ∧ AStep p2 p3 ∧
      Relation.ReflTransGen AStep p0 p3 ∧ ReservesPos p3 := by
  -- init: 1_000_000 / 1_000_000, fee 100, SPL/SPL
  obtain ⟨c1, h1⟩ := init_reachable hcmp hval hspl
  obtain ⟨pt, -, -, -, -, -, -, -, -, -, -, -, -, hd1, -⟩ := init_ok_inv _ _ _ _ _ h1
  simp only [initCtx, mintA, mintB, tpSpl, ai, tok] at hd1
  set p1 := c1.accounts.pool.data
  -- remove half
  obtain ⟨c2, h2⟩ := remove_reachable p1 (by rw [hd1]) (by rw [hd1])
    (by rw [hd1]; simp) (by rw [hd1]; simp) (by rw [hd1]; simp) (by rw [hd1]; simp)
    db hdb hds hex hval hspl
  obtain ⟨_e, _d, _s, _c, _r, x, y, ra2, rb2, -, -, -, -, -, -, -, -, -, -, -, hc2, hsa, hsb, hd2,
    -⟩ := remove_ok_inv _ _ _ h2
  obtain ⟨-, -, hxv, hyv, -⟩ := compute_remove_ok _ _ _ x y hc2
  obtain ⟨-, ha2⟩ := U64.checked_sub_some _ _ _ hsa
  obtain ⟨-, hb2⟩ := U64.checked_sub_some _ _ _ hsb
  simp only [removeCtx] at hd2 hxv hyv ha2 hb2
  rw [hd1] at hxv hyv ha2 hb2; simp at hxv hyv ha2 hb2
  have hra2 : ra2.val = 500000 := by omega
  have hrb2 : rb2.val = 500000 := by omega
  set p2 := c2.accounts.pool.data
  -- add 1000 CRIME (+ 1000 of the quote side)
  obtain ⟨c3, h3⟩ := add_reachable p2 (by rw [hd2, hd1]) (by rw [hd2, hd1]) (by rw [hd2, hd1])
    (by rw [hd2, hd1]) (by rw [hd2]; simp [hra2, hrb2]) (by rw [hd2]; simp [hra2, hrb2])
    (by rw [hd2]; simp [hra2, hrb2]) (by rw [hd2, U64.max_eq]; simp [hra2, hrb2])
    (by rw [hd2, U64.max_eq]; simp [hra2, hrb2]) db hdb hds hex hval hspl c hclk
  obtain ⟨_e, _d, _s, _c, _r, fia, q, ra3, rb3, -, -, -, -, -, -, -, -, -, hfs, -, -, hq3, hadds, hd3,
    -⟩ := add_ok_inv _ _ _ _ h3
  simp only [addCtx] at hfs hq3 hadds hd3
  rw [hd2, hd1] at hfs; simp only [] at hfs
  rw [faction_crime_kq] at hfs; simp at hfs; subst hfs
  simp only [ite_true] at hq3 hadds
  obtain ⟨q', hq', hq'v⟩ := quote_spec 1000#u64 p2.reserve_b p2.reserve_a 1000000#u64
    (by rw [hd2]; simp [hra2, hrb2]) (by rw [hd2]; simp [hra2, hrb2]) (by rw [hd2]; simp [hra2, hrb2])
  rw [hq'] at hq3; simp at hq3; subst hq3
  obtain ⟨ha3', hb3'⟩ := hadds
  have ha3 := U64.checked_add_some _ _ _ ha3'
  have hb3 := U64.checked_add_some _ _ _ hb3'
  rw [hd2] at ha3 hb3 hq'v; simp at ha3 hb3 hq'v
  set p3 := c3.accounts.pool.data
  -- swap 10_000 A → B
  obtain ⟨c4, h4⟩ := swap_reachable p3 (by rw [hd3, hd2, hd1]) (by rw [hd3, hd2, hd1])
    (by rw [hd3, hd2, hd1]) (by rw [hd3]; simp; omega) (by rw [hd3, U64.max_eq]; simp; omega)
    (by rw [hd3]; simp; omega) hval hspl c hclk
  refine ⟨p1, p2, p3, c4.accounts.pool.data, ⟨_, _, _, _, _, h1, rfl⟩,
    AStep.remove _ _ _ h2, AStep.add _ _ _ _ h3, AStep.swap _ _ _ _ _ h4, ?_, ?_⟩
  · exact .tail (.tail (.single (AStep.remove _ _ _ h2)) (AStep.add _ _ _ _ h3))
      (AStep.swap _ _ _ _ _ h4)
  · exact reserves_pos_forever p1 _ ⟨_, _, _, _, _, h1, rfl⟩
      (.tail (.tail (.single (AStep.remove _ _ _ h2)) (AStep.add _ _ _ _ h3))
        (AStep.swap _ _ _ _ _ h4))

end FffProofs.Amm.Witness
