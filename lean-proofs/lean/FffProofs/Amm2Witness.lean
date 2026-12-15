/- Non-vacuity for AMM batch 2 (targets 77-81, 19): concrete runs on which every hypothesis of
   the batch-2 theorems holds at once, given only that the opaque calls succeed (mint-policy
   check, token CPIs, `Clock::get`, `exit`, the ArbConfig read, the Pubkey ordering), the same
   convention as `AmmWitness.lean`. -/
import FffProofs.Amm2Price
import FffProofs.AmmWitness
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm.Witness2
open FffProofs.Amm FffProofs.Amm.Witness

/-- The pool `initialize_pool` writes on `initCtx` (1_000_000 / 1_000_000, fee 100, SPL/SPL). -/
theorem init_pool_eq (c1 : InitCtx)
    (h1 : instructions.initialize_pool.handler initCtx 100#u16 1000000#u64 1000000#u64 =
      ok (.Ok (), c1)) :
    c1.accounts.pool.data.mint_a = CRIME ∧ c1.accounts.pool.data.mint_b = KQ ∧
    c1.accounts.pool.data.reserve_a.val = 1000000 ∧ c1.accounts.pool.data.reserve_b.val = 1000000 ∧
    c1.accounts.pool.data.lp_fee_bps = 100#u16 ∧ c1.accounts.pool.data.token_program_a = SPL_ID ∧
    c1.accounts.pool.data.token_program_b = SPL_ID ∧ c1.accounts.pool.data.locked = false := by
  obtain ⟨pt, -, -, -, -, -, -, -, -, -, -, -, -, hd1, -⟩ := init_ok_inv _ _ _ _ _ h1
  simp only [initCtx, mintA, mintB, tpSpl, ai, tok, pool0] at hd1
  rw [hd1]; simp

/-- A swap of any amount `t` on an SPL/SPL pool with a 1% fee (generalises `swap_reachable`). -/
theorem swap_reachable_amt (p : state.pool.PoolState) (t : U64) (hf : p.lp_fee_bps = 100#u16)
    (hta : p.token_program_a = SPL_ID) (htb : p.token_program_b = SPL_ID)
    (he0 : 0 < t.val * 9900 / 10000) (hfit : p.reserve_a.val + t.val ≤ U64.max)
    (hout : 0 < p.reserve_b.val * (t.val * 9900 / 10000) / (p.reserve_a.val + t.val * 9900 / 10000))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ ctx', instructions.swap_sol_pool.handler (swapCtx p) t .AtoB 0#u64 = ok (.Ok (), ctx') := by
  obtain ⟨eff, he, hev⟩ := FffProofs.effective_input_spec t 100#u16 (by simp)
  simp at hev
  have ht := FffProofs.U64.val_le_max t
  obtain ⟨out, ho, hov⟩ := FffProofs.swap_output_spec p.reserve_a p.reserve_b eff
    (by rw [hev]; omega) (by rw [hev]; omega)
  rw [hev] at hov
  have hopos : 0 < out.val := by rw [hov]; exact hout
  obtain ⟨hole, -⟩ := FffProofs.swap_k_never_decreases t p.reserve_a p.reserve_b 100#u16
    eff out he ho
  have heff : eff.val ≤ U64.max := by rw [hev, U64.max_eq]; omega
  have hcast : (UScalar.cast .U64 eff).val = t.val * 9900 / 10000 := by
    rw [FffProofs.cast_U64_val_of_le eff heff, hev]
  obtain ⟨fee, hs, -⟩ := FffProofs.U64.checked_sub_of_le t (UScalar.cast .U64 eff)
    (by rw [hcast]; omega)
  obtain ⟨ra', hadd, hav⟩ := U64.checked_add_of_le p.reserve_a t hfit
  obtain ⟨rb', hsub, hbv⟩ := FffProofs.U64.checked_sub_of_le p.reserve_b out hole
  have hk := FffProofs.verify_k_invariant_passes t p.reserve_a p.reserve_b 100#u16 eff out
    ra' rb' he ho hav hbv
  rw [← effective_input_same] at he; rw [← swap_output_same] at ho; rw [← verify_k_same] at hk
  have he0' : eff ≠ 0#u128 := fun h0 => by rw [h0] at hev; simp at hev; omega
  have ho0 : out ≠ 0#u64 := fun h0 => by rw [h0] at hopos; simp at hopos
  have ht0 : 0 < t.val := by omega
  unfold instructions.swap_sol_pool.handler
  simp [swapCtx, mintA, mintB, tpSpl, ai, hval, hspl, hclk, amm_unfold, hf, hta, htb, he, ho,
    helpers.math.check_effective_input_nonzero, helpers.math.check_swap_output_nonzero, he0', ho0,
    amm_try_from_eq eff heff, hs, hadd, hsub, hk, spl_ne_t22, ht0]

/-- **Target 80 non-vacuity.** A fresh init (the pool account arrives zeroed: `pool0.locked =
    false`) followed by a successful swap: `locked_false_forever`'s hypotheses all hold. -/
theorem locked_run_not_vacuous
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ p q, InitializedFresh p ∧ AStep p q ∧ Relation.ReflTransGen AStep p q ∧ q.locked = false := by
  obtain ⟨c1, h1⟩ := init_reachable hcmp hval hspl
  obtain ⟨ma, mb, ra, rb, hf, hta, htb, -⟩ := init_pool_eq c1 h1
  obtain ⟨c2, h2⟩ := swap_reachable c1.accounts.pool.data hf hta htb (by omega)
    (by rw [U64.max_eq]; omega) (by omega) hval hspl c hclk
  have hfresh : InitializedFresh c1.accounts.pool.data :=
    ⟨initCtx, c1, _, _, _, rfl, h1, rfl⟩
  have hs : AStep c1.accounts.pool.data c2.accounts.pool.data := AStep.swap _ _ _ _ _ h2
  exact ⟨_, _, hfresh, hs, .single hs, locked_false_forever _ _ hfresh (.single hs)⟩

/-- **Targets 78/79 non-vacuity.** A successful remove on the init pool: `remove_exact`,
    `remove_proportional` and `removes_never_empty` (one-step chain) all apply. -/
theorem remove_run_not_vacuous
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (db : anchor_lang.DataBorrow)
    (hdb : ∀ i, anchor_lang.AccountInfoData.try_borrow_data i = ok db)
    (hds : ∀ s, anchor_lang.accounts_regionfree.AccountDeserialize.Blanket.try_deserialize
      state.arb_config_reader.ArbConfig s = ok (.Ok cfg0, s))
    (hex : ∀ (a : anchor_lang.accounts_regionfree.Account state.pool.PoolState)
      (k : anchor_lang.Pubkey), anchor_lang.accounts_regionfree.Account.exit a k = ok (.Ok ())) :
    ∃ p q, Relation.TransGen RStep p q ∧ 1000 ≤ q.reserve_a.val ∧ 1000 ≤ q.reserve_b.val := by
  obtain ⟨c1, h1⟩ := init_reachable hcmp hval hspl
  obtain ⟨ma, mb, ra, rb, hf, hta, htb, -⟩ := init_pool_eq c1 h1
  obtain ⟨c2, h2⟩ := remove_reachable c1.accounts.pool.data hta htb
    (by rw [ra]; norm_num) (by rw [rb]; norm_num) (by rw [ra]; norm_num) (by rw [rb]; norm_num) db hdb hds hex hval hspl
  have hr : Relation.TransGen RStep (removeCtx c1.accounts.pool.data).accounts.pool.data
      c2.accounts.pool.data := .single (RStep.remove _ _ _ h2)
  exact ⟨_, _, hr, removes_never_empty _ _ hr⟩

/-- **Target 77 non-vacuity.** One successful add on the init pool (CRIME side A, so `fia = true`)
    is an `AddChain true 1` from a pool with a positive faction reserve. -/
theorem add_chain_not_vacuous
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
    ∃ p q, AddChain true 1 p q ∧ 0 < fres true p := by
  obtain ⟨c1, h1⟩ := init_reachable hcmp hval hspl
  obtain ⟨ma, mb, ra, rb, hf, hta, htb, -⟩ := init_pool_eq c1 h1
  obtain ⟨c2, h2⟩ := add_reachable c1.accounts.pool.data ma mb hta htb (by omega)
    (by rw [ra, rb]; norm_num) (by rw [ra, rb]; norm_num) (by rw [ra, U64.max_eq]; omega)
    (by rw [ra, rb, U64.max_eq]; omega) db hdb hds hex hval hspl c hclk
  have hs : AddStepO true (addCtx c1.accounts.pool.data).accounts.pool.data c2.accounts.pool.data :=
    ⟨_, _, _, _, h2, rfl, rfl, by simp only [addCtx]; rw [ma, mb]; exact faction_crime_kq⟩
  refine ⟨_, _, AddChain.cons 0 _ _ _ (AddChain.nil _) hs, ?_⟩
  simp only [fres, addCtx, ite_true]; omega

/-- **Target 19 non-vacuity.** On the init pool: swap 10_000, then 10_000 on the result, and
    (separately) 20_000 from the start: all three succeed, so `split_swap_handler_atob`'s
    hypotheses hold together. -/
theorem split_not_vacuous
    (hcmp : anchor_lang.Pubkey.Insts.CoreCmpPartialOrdPubkey.partial_cmp CRIME KQ = ok (some .lt))
    (hval : ∀ i, helpers.mint_policy.validate_amount_preserving_mint i = ok (.Ok ()))
    (hspl : ∀ a b c d e f g s, helpers.transfers.transfer_spl a b c d e f g s = ok (.Ok ()))
    (c : anchor_lang.Clock) (hclk : anchor_lang.Clock.get = ok (.Ok c)) :
    ∃ (c1 c1' c2 c2' cc cc' : SwapCtx),
      instructions.swap_sol_pool.handler c1 10000#u64 .AtoB 0#u64 = ok (.Ok (), c1') ∧
      instructions.swap_sol_pool.handler c2 10000#u64 .AtoB 0#u64 = ok (.Ok (), c2') ∧
      instructions.swap_sol_pool.handler cc 20000#u64 .AtoB 0#u64 = ok (.Ok (), cc') ∧
      c2.accounts.pool.data = c1'.accounts.pool.data ∧
      cc.accounts.pool.data = c1.accounts.pool.data := by
  obtain ⟨c0, h0⟩ := init_reachable hcmp hval hspl
  obtain ⟨ma, mb, ra, rb, hf, hta, htb, -⟩ := init_pool_eq c0 h0
  set p := c0.accounts.pool.data
  obtain ⟨c1', h1⟩ := swap_reachable_amt p 10000#u64 hf hta htb (by simp)
    (by rw [ra, U64.max_eq]; simp) (by rw [ra, rb]; simp) hval hspl c hclk
  obtain ⟨eff, out, ra1, rb1, -, -, -, he, ho, -, hadd, hsub, hd, -⟩ :=
    swap_ok_inv_atob _ _ _ _ h1
  simp only [swapCtx] at he ho hadd hsub hd
  rw [hf, effective_input_same] at he
  obtain ⟨e', he', he'v⟩ := FffProofs.effective_input_spec 10000#u64 100#u16 (by simp)
  rw [he'] at he; simp at he; subst he
  simp at he'v
  rw [swap_output_same] at ho
  obtain ⟨o', ho', ho'v⟩ := FffProofs.swap_output_spec p.reserve_a p.reserve_b e'
    (by rw [he'v]; omega) (by rw [he'v]; omega)
  rw [ho'] at ho; simp at ho; subst ho
  rw [he'v, ra, rb] at ho'v; norm_num at ho'v
  have e1 := U64.checked_add_some _ _ _ hadd
  obtain ⟨-, e2⟩ := U64.checked_sub_some _ _ _ hsub
  rw [ra] at e1; rw [rb, ho'v] at e2; norm_num at e1 e2
  obtain ⟨c2', h2⟩ := swap_reachable_amt c1'.accounts.pool.data 10000#u64
    (by rw [hd]; exact hf) (by rw [hd]; exact hta) (by rw [hd]; exact htb) (by simp)
    (by rw [hd]; simp only; rw [e1, U64.max_eq]; simp) (by rw [hd]; simp only; rw [e1, e2]; simp)
    hval hspl c hclk
  obtain ⟨cc', hc⟩ := swap_reachable_amt p 20000#u64 hf hta htb (by simp)
    (by rw [ra, U64.max_eq]; simp) (by rw [ra, rb]; simp) hval hspl c hclk
  exact ⟨_, _, _, _, _, _, h1, h2, hc, rfl, rfl⟩

end FffProofs.Amm.Witness2
