/- Non-vacuity for target 15: a concrete pool (CRIME / KQ, SPL/SPL, fee 1%) with two
   distinct vaults, a concrete token ledger, the live `initialize_pool` and one live swap, with
   every ledger move built as TOK describes it. So the hypotheses of `init_vaults` and of the
   `Step.swapAtoB` constructor are all satisfiable at once, and the vault-coverage conclusions are about real runs. Opaque calls
   are assumed to succeed, as in every AMM witness. -/
import FffProofs.Amm2Vault
import FffProofs.Amm2Witness
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm.VaultWitness
open FffProofs.Amm FffProofs.Amm.Witness FffProofs.Amm.Witness2 FffProofs.Amm.Vault

def VA : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 7#u8)   -- vault A
def VB : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 8#u8)   -- vault B
def UA : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 9#u8)   -- user's token A
def UB : anchor_lang.Pubkey := Array.make 32#usize (List.replicate 32 10#u8)  -- user's token B

theorem va_ne_ua : VA ≠ UA := pk_ne _ _ _ _ (by decide)
theorem ua_ne_va : UA ≠ VA := pk_ne _ _ _ _ (by decide)
theorem vb_ne_ub : VB ≠ UB := pk_ne _ _ _ _ (by decide)
theorem ub_ne_vb : UB ≠ VB := pk_ne _ _ _ _ (by decide)
theorem va_ne_vb : VA ≠ VB := pk_ne _ _ _ _ (by decide)
theorem vb_ne_va : VB ≠ VA := pk_ne _ _ _ _ (by decide)
theorem ua_ne_vb : UA ≠ VB := pk_ne _ _ _ _ (by decide)
theorem ub_ne_va : UB ≠ VA := pk_ne _ _ _ _ (by decide)
theorem ua_ne_ub : UA ≠ UB := pk_ne _ _ _ _ (by decide)
theorem ub_ne_ua : UB ≠ UA := pk_ne _ _ _ _ (by decide)
theorem va_ne_ub : VA ≠ UB := pk_ne _ _ _ _ (by decide)
theorem vb_ne_ua : VB ≠ UA := pk_ne _ _ _ _ (by decide)
theorem ku_ne_kp : KU ≠ KP := pk_ne _ _ _ _ (by decide)

/-! ## A transfer as TOK describes it -/

def xfer (L : Ledger) (src dst : Pubkey) (amt : Nat) : Ledger := fun k =>
  if k = src then { L src with amount := (L src).amount - amt }
  else if k = dst then { L dst with amount := (L dst).amount + amt } else L k

theorem xfer_ok (L : Ledger) (src mint dst auth : Pubkey) (amt : Nat) (hne : src ≠ dst)
    (h1 : (L src).mint = mint) (h2 : (L dst).mint = mint) (hle : amt ≤ (L src).amount)
    (ha : auth = (L src).owner) : TransferOk L (xfer L src dst amt) src mint dst auth amt := by
  refine ⟨h1, h2, hle, Or.inl ha, ?_, ?_, ?_⟩
  · intro k; unfold xfer
    by_cases e1 : k = src
    · subst e1; simp
    · by_cases e2 : k = dst
      · subst e2; simp [e1]
      · simp [e1, e2]
  · intro k; left; unfold xfer
    by_cases e1 : k = src
    · subst e1; simp
    · by_cases e2 : k = dst
      · subst e2; simp [e1]
      · simp [e1, e2]
  · intro k; unfold xfer
    by_cases e1 : k = src
    · subst e1; simp [hne]
    · by_cases e2 : k = dst
      · subst e2; simp [e1, hne]
      · simp [e1, e2, hne]

/-! ## Contexts with two distinct vaults -/

def initCtxV : InitCtx :=
  { initCtx with accounts := { initCtx.accounts with
      vault_a := tok CRIME VA, vault_b := tok KQ VB,
      source_a := tok CRIME UA, source_b := tok KQ UB } }

theorem init_reachableV
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ())) :
    ∃ ctx', instructions.initialize_pool.handler initCtxV 100#u16 1000000#u64 1000000#u64 =
      ok (.Ok (), ctx') := by
  unfold instructions.initialize_pool.handler
  simp [initCtxV, initCtx, mintA, mintB, tpSpl, ai, hcmp, hval, hspl, amm_unfold,
    instructions.initialize_pool.infer_pool_type, spl_id_eq, crime_ne_kq, spl_ne_t22, max_lp_fee_val]

theorem init_poolV (c1 : InitCtx)
    (h1 : instructions.initialize_pool.handler initCtxV 100#u16 1000000#u64 1000000#u64 =
      ok (.Ok (), c1)) :
    c1.accounts.pool.data.mint_a = CRIME ∧ c1.accounts.pool.data.mint_b = KQ ∧
    c1.accounts.pool.data.vault_a = VA ∧ c1.accounts.pool.data.vault_b = VB ∧
    c1.accounts.pool.data.reserve_a.val = 1000000 ∧ c1.accounts.pool.data.reserve_b.val = 1000000 ∧
    c1.accounts.pool.data.lp_fee_bps = 100#u16 ∧ c1.accounts.pool.data.token_program_a = SPL_ID ∧
    c1.accounts.pool.data.token_program_b = SPL_ID := by
  obtain ⟨pt, -, -, -, -, -, -, -, -, -, -, -, -, hd1, -⟩ := init_ok_inv _ _ _ _ _ h1
  simp only [initCtxV, initCtx, mintA, mintB, tpSpl, ai, tok, pool0] at hd1
  rw [hd1]; simp

def swapCtxV (p : state.pool.PoolState) : SwapCtx :=
  { swapCtx p with accounts := { (swapCtx p).accounts with
      vault_a := tok CRIME VA, vault_b := tok KQ VB,
      user_token_a := tok CRIME UA, user_token_b := tok KQ UB } }

theorem swap_reachableV (p : state.pool.PoolState) (hf : p.lp_fee_bps = 100#u16)
    (hta : p.token_program_a = SPL_ID) (htb : p.token_program_b = SPL_ID)
    (hra : 0 < p.reserve_a.val) (hfit : p.reserve_a.val + 10000 ≤ U64.max)
    (hout : p.reserve_a.val + 9900 ≤ p.reserve_b.val * 9900)
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ ctx', instructions.swap_sol_pool.handler (swapCtxV p) 10000#u64 .AtoB 0#u64 =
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
  simp [swapCtxV, swapCtx, mintA, mintB, tpSpl, ai, hval, hspl, hclk, amm_unfold, hf, hta, htb, he,
    ho, helpers.math.check_effective_input_nonzero, helpers.math.check_swap_output_nonzero, he0, ho0,
    amm_try_from_eq eff heff, hs, hadd, hsub, hk, spl_ne_t22]

/-! ## The ledger -/

/-- Before init: the two fresh vaults (owned by the pool PDA KP, empty) and the admin's / user's
    token accounts (owned by KU, 10_000_000 each). -/
def L0 : Ledger := fun k =>
  if k = VA then ⟨CRIME, KP, none, 0⟩ else if k = VB then ⟨KQ, KP, none, 0⟩
  else if k = UA then ⟨CRIME, KU, none, 10000000⟩ else if k = UB then ⟨KQ, KU, none, 10000000⟩
  else ⟨KV, KV, none, 0⟩

theorem L0_va : L0 VA = ⟨CRIME, KP, none, 0⟩ := by simp [L0]
theorem L0_vb : L0 VB = ⟨KQ, KP, none, 0⟩ := by simp [L0, vb_ne_va]
theorem L0_ua : L0 UA = ⟨CRIME, KU, none, 10000000⟩ := by simp [L0, ua_ne_va, ua_ne_vb]
theorem L0_ub : L0 UB = ⟨KQ, KU, none, 10000000⟩ := by simp [L0, ub_ne_va, ub_ne_vb, ub_ne_ua]

def L1 : Ledger := xfer L0 UA VA 1000000
def L2 : Ledger := xfer L1 UB VB 1000000

theorem L1_ub : L1 UB = ⟨KQ, KU, none, 10000000⟩ := by simp [L1, xfer, ub_ne_ua, ub_ne_va, L0_ub]
theorem L1_vb : L1 VB = ⟨KQ, KP, none, 0⟩ := by simp [L1, xfer, vb_ne_va, L0_vb]; decide
theorem L2_va : L2 VA = ⟨CRIME, KP, none, 1000000⟩ := by
  simp [L2, L1, xfer, va_ne_ub, va_ne_vb, L0_va, va_ne_ua]
theorem L2_vb : L2 VB = ⟨KQ, KP, none, 1000000⟩ := by
  simp [L2, xfer, vb_ne_ub, L1_vb]
theorem L2_ua : L2 UA = ⟨CRIME, KU, none, 9000000⟩ := by
  simp [L2, L1, xfer, ua_ne_ub, ua_ne_vb, L0_ua]
theorem L2_ub : L2 UB = ⟨KQ, KU, none, 9000000⟩ := by simp [L2, xfer, L1_ub]

/-- **Target 15 non-vacuity.** The live `initialize_pool` on two distinct fresh vaults, with both
    seed deposits built as TOK describes them, followed by one live A→B swap whose two legs are
    built the same way: every hypothesis of `init_vaults` and of `Step.swapAtoB` holds, and the
    vaults cover the reserves before and after the swap. -/
theorem vault_run_not_vacuous
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ (c1 : InitCtx) (w1 : World),
      instructions.initialize_pool.handler initCtxV 100#u16 1000000#u64 1000000#u64 =
        ok (.Ok (), c1) ∧
      TransferOk L0 L1 initCtxV.accounts.source_a.info.key initCtxV.accounts.mint_a.info.key
        initCtxV.accounts.vault_a.info.key initCtxV.accounts.admin.info.key 1000000 ∧
      TransferOk L1 L2 initCtxV.accounts.source_b.info.key initCtxV.accounts.mint_b.info.key
        initCtxV.accounts.vault_b.info.key initCtxV.accounts.admin.info.key 1000000 ∧
      VaultsOk L2 KP c1.accounts.pool.data 0 0 ∧
      Step KP ⟨L2, c1.accounts.pool.data⟩ w1 ∧ VaultsOk w1.L KP w1.pool 0 0 := by
  obtain ⟨c1, h1⟩ := init_reachableV hcmp hval hspl
  have hla : TransferOk L0 L1 UA CRIME VA KU 1000000 :=
    xfer_ok _ _ _ _ _ _ ua_ne_va (by rw [L0_ua]) (by rw [L0_va]) (by rw [L0_ua]; simp)
      (by rw [L0_ua])
  have hlb : TransferOk L1 L2 UB KQ VB KU 1000000 :=
    xfer_ok _ _ _ _ _ _ ub_ne_vb (by rw [L1_ub]) (by rw [L1_vb]) (by rw [L1_ub]; simp)
      (by rw [L1_ub])
  have hinit := init_vaults initCtxV c1 _ _ _ KP L0 L1 L2 h1
    (by simp [initCtxV, initCtx, sgn, ai, ku_ne_kp]) (by simp [initCtxV, initCtx, tok, ai, mintA, L0_va])
    (by simp [initCtxV, initCtx, tok, ai, mintB, L0_vb]) (by simpa [initCtxV, initCtx, tok, ai, mintA, sgn])
    (by simpa [initCtxV, initCtx, tok, ai, mintB, sgn])
  obtain ⟨ma, mb, hva, hvb, ra, rb, hf, hta, htb⟩ := init_poolV c1 h1
  set p := c1.accounts.pool.data
  obtain ⟨c2, h2⟩ := swap_reachableV p hf hta htb (by omega) (by rw [U64.max_eq]; omega)
    (by omega) hval hspl c hclk
  obtain ⟨_e, out, ra', rb', -, -, -, -, ho, -, hadd, hsub, hd, -⟩ := swap_ok_inv_atob _ _ _ _ h2
  obtain ⟨hle, e2⟩ := U64.checked_sub_some _ _ _ hsub
  simp only [swapCtxV, swapCtx] at hle e2 hd
  -- the two swap legs, as TOK describes them
  set L3 := xfer L2 UA VA 10000
  set L4 := xfer L3 VB UB out.val
  have hin : TransferOk L2 L3 UA CRIME VA KU 10000 :=
    xfer_ok _ _ _ _ _ _ ua_ne_va (by rw [L2_ua]) (by rw [L2_va]) (by rw [L2_ua]; simp)
      (by rw [L2_ua])
  have L3_vb : L3 VB = ⟨KQ, KP, none, 1000000⟩ := by simp [L3, xfer, vb_ne_ua, vb_ne_va, L2_vb]
  have hout : TransferOk L3 L4 VB KQ UB KP out.val :=
    xfer_ok _ _ _ _ _ _ vb_ne_ub (by rw [L3_vb])
      (by simp [L3, xfer, ub_ne_ua, ub_ne_va, L2_ub]) (by rw [L3_vb]; simp; omega) (by rw [L3_vb])
  have hstep : Step KP ⟨L2, p⟩ ⟨L4, c2.accounts.pool.data⟩ := by
    refine Step.swapAtoB (swapCtxV p) c2 10000#u64 0#u64 L3 L4 ⟨L2, p⟩ rfl h2
      (by simp [swapCtxV, swapCtx, sgn, ai, ku_ne_kp]) (by simp [swapCtxV, swapCtx, tok, ai, hva])
      (by simp [swapCtxV, swapCtx, tok, ai, hvb]) (by simpa [swapCtxV, swapCtx, tok, ai, mintA, sgn]) ?_
    intro a _ hb
    have : a.val = out.val := by rw [hd] at hb; simp only [swapCtxV, swapCtx] at hb; omega
    rw [this]; simpa [swapCtxV, swapCtx, tok, ai, mintB] using hout
  exact ⟨c1, _, h1, by simpa [initCtxV, initCtx, tok, ai, mintA, sgn],
    by simpa [initCtxV, initCtx, tok, ai, mintB, sgn], hinit.1, hstep,
    vaults_cover_reserves KP 0 0 _ _ (.single hstep) hinit.1⟩

end FffProofs.Amm.VaultWitness
