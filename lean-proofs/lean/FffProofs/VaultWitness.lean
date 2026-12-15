/- Non-vacuity for the vault theorems: a concrete conversion (250 raw ZIG → 2 raw MOTION) on
   which the live `convert` and `convert_v2` handlers return Ok and every hypothesis of
   `convert_never_loses`, `convert_v2_never_loses`, `convert_is_step` and `inv21_forever` holds
   at once. The token CPI is opaque, so (as for the staking witnesses) we assume it returns Ok. -/
import FffProofs.VaultSupply
open Aeneas Aeneas.Std Result fff_vault
namespace FffProofs.Vault.Witness
open FffProofs.Vault
set_option linter.unusedSimpArgs false

def key (n : U8) : Pubkey := Array.make 32#usize (List.replicate 32 n) (by simp)
def U : Pubkey := key 1#u8
def UI : Pubkey := key 2#u8
def UO : Pubkey := key 3#u8
def VI : Pubkey := key 4#u8
def VO : Pubkey := key 5#u8
def VC : Pubkey := key 6#u8
def TP : Pubkey := key 7#u8
def K0 : Pubkey := key 0#u8

def info (k : Pubkey) : anchor_lang.AccountInfoData := ⟨k, 0#u64, false, false, K0⟩

def ctx0 : ConvCtx where
  program_id := key 9#u8
  accounts :=
    { user := ⟨info U⟩
      vault_config := ⟨⟨255#u8⟩, info VC, ()⟩
      user_input_account := ⟨CRIME, U, 1000#u64, info UI⟩
      user_output_account := ⟨PROFIT, U, 0#u64, info UO⟩
      input_mint := ⟨6#u8, info CRIME⟩
      output_mint := ⟨6#u8, info PROFIT⟩
      vault_input := ⟨CRIME, VC, 5000#u64, info VI⟩
      vault_output := ⟨PROFIT, VC, 70#u64, info VO⟩
      token_program := ⟨(), info TP, TP⟩ }
  bumps := ⟨0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8⟩
  remaining_accounts := (Std.Array.empty anchor_lang.AccountInfoData).to_slice
  _p := ()

theorem convert_reachable
    (hcpi : ∀ a b c d e f g h i, helpers.hook_helper.transfer_t22_checked a b c d e f g h i
      = ok (.Ok ())) :
    instructions.convert.handler ctx0 250#u64 = ok (.Ok (), ctx0) := by
  have h2 := crime_ne_profit
  unfold instructions.convert.handler
  simp only [ctx0, info, anchor_spl.token_interface.MintAccount.key, bind_tc_ok, compute_output_eq]
  unfold instructions.convert.compute_output_with_mints
  obtain ⟨q, hq, hqv⟩ := div100 250#u64
  obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (Std.Array.empty anchor_lang.AccountInfoData).to_slice.len
    (y := 2#usize) (by simp)
  have hm0 : m.val = 0 := by simpa using hmv
  simp [ctx0, info, hcpi, h2, hq, hqv, hm, hm0, anchor_spl.token_interface.MintAccount.key, lift,
    core.result.Result.Insts.CoreOpsTry.branch, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    anchor_lang.accounts_regionfree.InterfaceData.to_account_info,
    anchor_spl.token_interface.TokenAccountAccount.to_account_info,
    anchor_spl.token_interface.MintAccount.to_account_info, anchor_lang.SignerData.to_account_info,
    anchor_lang.accounts_regionfree.Account.to_account_info,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref,
    core.slice.Slice.split_at]

/-- The live `convert_v2` in delta mode (`amount_in = 0`, `pre_balance = 750`, balance 1000):
    effective amount 250, output 2 ≥ `minimum_output` 2. -/
theorem convert_v2_reachable
    (hcpi : ∀ a b c d e f g h i, helpers.hook_helper.transfer_t22_checked a b c d e f g h i
      = ok (.Ok ())) :
    instructions.convert_v2.handler ctx0 0#u64 2#u64 750#u64 = ok (.Ok (), ctx0) := by
  have h2 := crime_ne_profit
  have hs : U64.checked_sub 1000#u64 750#u64 = some 250#u64 := by
    have := U64.checked_sub_bv_spec 1000#u64 750#u64
    split at this
    · rename_i z hz; rw [hz]; congr 1; apply UScalar.eq_of_val_eq; simp at this ⊢; omega
    · simp at this
  unfold instructions.convert_v2.handler
  simp only [ctx0, info, anchor_spl.token_interface.MintAccount.key, bind_tc_ok, compute_output_eq,
    anchor_lang.SignerData.key, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq]
  unfold instructions.convert.compute_output_with_mints
  obtain ⟨q, hq, hqv⟩ := div100 250#u64
  obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (Std.Array.empty anchor_lang.AccountInfoData).to_slice.len
    (y := 2#usize) (by simp)
  have hm0 : m.val = 0 := by simpa using hmv
  simp [hcpi, h2, hq, hqv, hm, hm0, hs, core.option.Option.ok_or, lift,
    core.result.Result.Insts.CoreOpsTry.branch, anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
    core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    anchor_lang.accounts_regionfree.InterfaceData.to_account_info,
    anchor_spl.token_interface.TokenAccountAccount.to_account_info,
    anchor_spl.token_interface.MintAccount.to_account_info, anchor_lang.SignerData.to_account_info,
    anchor_lang.accounts_regionfree.Account.to_account_info,
    anchor_lang.accounts_regionfree.Account.Insts.CoreOpsDerefDeref.deref,
    core.slice.Slice.split_at]

/-- The ledger before: the user holds 1000 ZIG; the vault holds 5000 ZIG and 70 MOTION. -/
def L0 : Ledger := fun k =>
  if k = UI then ⟨CRIME, U, none, 1000⟩ else if k = VI then ⟨CRIME, VC, none, 5000⟩
  else if k = VO then ⟨PROFIT, VC, none, 70⟩ else if k = UO then ⟨PROFIT, U, none, 0⟩
  else ⟨K0, K0, none, 0⟩
/-- After leg 1 (250 ZIG user → vault). -/
def L1 : Ledger := fun k =>
  if k = UI then ⟨CRIME, U, none, 750⟩ else if k = VI then ⟨CRIME, VC, none, 5250⟩
  else if k = VO then ⟨PROFIT, VC, none, 70⟩ else if k = UO then ⟨PROFIT, U, none, 0⟩
  else ⟨K0, K0, none, 0⟩
/-- After leg 2 (2 MOTION vault → user). -/
def L2 : Ledger := fun k =>
  if k = UI then ⟨CRIME, U, none, 750⟩ else if k = VI then ⟨CRIME, VC, none, 5250⟩
  else if k = VO then ⟨PROFIT, VC, none, 68⟩ else if k = UO then ⟨PROFIT, U, none, 2⟩
  else ⟨K0, K0, none, 0⟩

def S0 : Finset Pubkey := {VI, VO}

theorem dUI_VI : UI ≠ VI := by decide
theorem dUI_VO : UI ≠ VO := by decide
theorem dUI_UO : UI ≠ UO := by decide
theorem dVI_VO : VI ≠ VO := by decide
theorem dVI_UO : VI ≠ UO := by decide
theorem dVO_UO : VO ≠ UO := by decide
theorem dU_VC : U ≠ VC := by decide
theorem dK0_VC : K0 ≠ VC := by decide

macro "wit_cases" : tactic => `(tactic| (
  intro k
  by_cases h1 : k = UI
  · subst h1; simp [L0, L1, L2, dUI_VI, dUI_VO, dUI_UO, dVI_VO, dVI_UO, dVO_UO, dUI_VI.symm, dUI_VO.symm, dUI_UO.symm, dVI_VO.symm, dVI_UO.symm, dVO_UO.symm]
  by_cases h2 : k = VI
  · subst h2; simp [L0, L1, L2, dUI_VI, dUI_VO, dUI_UO, dVI_VO, dVI_UO, dVO_UO, dUI_VI.symm, dUI_VO.symm, dUI_UO.symm, dVI_VO.symm, dVI_UO.symm, dVO_UO.symm]
  by_cases h3 : k = VO
  · subst h3; simp [L0, L1, L2, dUI_VI, dUI_VO, dUI_UO, dVI_VO, dVI_UO, dVO_UO, dUI_VI.symm, dUI_VO.symm, dUI_UO.symm, dVI_VO.symm, dVI_UO.symm, dVO_UO.symm]
  by_cases h4 : k = UO
  · subst h4; simp [L0, L1, L2, dUI_VI, dUI_VO, dUI_UO, dVI_VO, dVI_UO, dVO_UO, dUI_VI.symm, dUI_VO.symm, dUI_UO.symm, dVI_VO.symm, dVI_UO.symm, dVO_UO.symm]
  simp [L0, L1, L2, h1, h2, h3, h4]))

theorem leg1 : TransferOk L0 L1 UI CRIME VI U 250 := by
  refine ⟨by simp [L0], by simp [L0, dUI_VI.symm], by simp [L0], by simp [L0], ?_, ?_, ?_⟩ <;>
  wit_cases

theorem leg2 : TransferOk L1 L2 VO PROFIT UO VC 2 := by
  refine ⟨by simp [L1, dUI_VO.symm, dVI_VO.symm], by simp [L1, dUI_UO.symm, dVI_UO.symm, dVO_UO.symm],
    by simp [L1, dUI_VO.symm, dVI_VO.symm], by simp [L1, dUI_VO.symm, dVI_VO.symm], ?_, ?_, ?_⟩ <;>
  wit_cases

theorem nodel0 : NoDelegate L0 VC := by
  intro k _; unfold L0; split_ifs <;> rfl

theorem covers0 : Covers L0 VC S0 := by
  intro k hk
  unfold L0 at hk
  split_ifs at hk with h1 h2 h3 h4 <;> simp_all [S0, dU_VC, dK0_VC]

theorem hold0 : Hold L0 VC wt S0 = 12000 := by
  simp [Hold, S0, val, L0, wt, dVI_VO, dUI_VI.symm, dUI_VO.symm, dVI_VO.symm, crime_ne_profit]

theorem hold2 : Hold L2 VC wt S0 = 12050 := by
  simp [Hold, S0, val, L2, wt, dVI_VO, dUI_VI.symm, dUI_VO.symm, dVI_VO.symm, crime_ne_profit]

/-- Non-vacuity of target 20 on the live `convert`: on this world every hypothesis of
    `convert_never_loses` holds, the CPIs it names are exactly legs 1 and 2, and the vault's
    `ZIG + ZAG + 100 × MOTION` goes from 12000 to 12050 (= + 250 mod 100). -/
theorem convert_never_loses_not_vacuous
    (hcpi : ∀ a b c d e f g h i, helpers.hook_helper.transfer_t22_checked a b c d e f g h i
      = ok (.Ok ())) :
    instructions.convert.handler ctx0 250#u64 = ok (.Ok (), ctx0) ∧
    ctx0.accounts.user.info.key ≠ VC ∧ NoDelegate L0 VC ∧ Covers L0 VC S0 ∧
    (L0 ctx0.accounts.vault_input.info.key).owner = VC ∧
    (L0 ctx0.accounts.vault_output.info.key).owner = VC ∧
    TransferOk L0 L1 ctx0.accounts.user_input_account.info.key ctx0.accounts.input_mint.info.key
      ctx0.accounts.vault_input.info.key ctx0.accounts.user.info.key (250#u64 : U64).val ∧
    TransferOk L1 L2 ctx0.accounts.vault_output.info.key ctx0.accounts.output_mint.info.key
      ctx0.accounts.user_output_account.info.key ctx0.accounts.vault_config.info.key 2 ∧
    (L0 ctx0.accounts.user_output_account.info.key).owner ≠ VC ∧
    Hold L0 VC wt S0 = 12000 ∧ Hold L2 VC wt S0 = 12050 := by
  refine ⟨convert_reachable hcpi, dU_VC, nodel0, covers0, ?_, ?_, leg1, leg2, ?_, hold0, hold2⟩
  · simp [ctx0, info, L0, dUI_VI.symm]
  · simp [ctx0, info, L0, dUI_VO.symm, dVI_VO.symm]
  · simp [ctx0, info, L0, dUI_UO.symm, dVI_UO.symm, dVO_UO.symm, dU_VC]

/-- Supplies in the toy world: all the ZIG and MOTION there is. -/
def s0 (m : Pubkey) : Int := if m = CRIME then 6000 else if m = PROFIT then 70 else 0

/-- Non-vacuity of target 21 (`inv21_forever`): the toy world starts with both inequalities
    and no vault delegates, and the live conversion above is a `ConvStep` of a run. -/
theorem inv21_not_vacuous :
    Inv21 s0 L0 VC S0 ∧ NoDelegate L0 VC ∧
    Relation.ReflTransGen (Step21 VC S0) (s0, L0) (s0, L2) := by
  refine ⟨?_, nodel0, Relation.ReflTransGen.single (Or.inl ⟨rfl, covers0, L1, UI, CRIME, VI, U, VO,
    PROFIT, UO, VC, 250, 2, ?_, leg1, leg2, dU_VC, ?_, ?_⟩)⟩
  · simp [Inv21, InvN, Hold, S0, val, L0, ind, s0, dVI_VO, dUI_VI.symm, dUI_VO.symm, dVI_VO.symm,
      crime_ne_profit, crime_ne_fraud, fraud_ne_profit, Ne.symm crime_ne_profit, Ne.symm crime_ne_fraud,
      Ne.symm fraud_ne_profit]
  · simp [convSpec, crime_ne_profit]
  · simp [L0, dUI_VI.symm]
  · simp [L0, dUI_VO.symm, dVI_VO.symm]

end FffProofs.Vault.Witness
