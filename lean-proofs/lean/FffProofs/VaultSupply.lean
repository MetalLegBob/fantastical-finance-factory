import FffProofs.VaultValue
import Mathlib.Logic.Relation
open Aeneas Aeneas.Std Result fff_vault
namespace FffProofs.Vault
set_option linter.unusedSimpArgs false

/-- Weight 1 on mint `m`, 0 elsewhere: `Hold L VC (ind m) S` is the vault's balance of `m`. -/
def ind (m k : Pubkey) : Nat := if k = m then 1 else 0

/-- Target 21's two inequalities on numbers: (a) vault ZIG + ZAG ≥ 100 × circulating MOTION;
    (b) 100 × vault MOTION ≥ circulating ZIG + ZAG. Circulating = supply − vault. -/
def InvN (sC sF sP hC hF hP : Int) : Prop :=
  100 * (sP - hP) ≤ hC + hF ∧ (sC - hC) + (sF - hF) ≤ 100 * hP

/-- The same on a ledger, with `s` the supply of each mint. -/
def Inv21 (s : Pubkey → Int) (L : Ledger) (VC : Pubkey) (S : Finset Pubkey) : Prop :=
  InvN (s CRIME) (s FRAUD) (s PROFIT) (Hold L VC (ind CRIME) S) (Hold L VC (ind FRAUD) S)
    (Hold L VC (ind PROFIT) S)

/-- Target 21, conversion step: a conversion the spec allows, carried out as the two Token-2022
    legs (T22V), keeps both inequalities (supplies do not change: transfers neither mint nor
    burn). -/
theorem conv_keeps_inv21 (s : Pubkey → Int) (L L1 L2 : Ledger) (ui i vi u vo o uo vc VC : Pubkey)
    (eff out : Nat) (S : Finset Pubkey) (hspec : convSpec i o eff = some out)
    (hT1 : TransferOk L L1 ui i vi u eff) (hT2 : TransferOk L1 L2 vo o uo vc out)
    (hU : u ≠ VC) (hD : NoDelegate L VC) (hS : Covers L VC S)
    (hvi : (L vi).owner = VC) (hvo : (L vo).owner = VC) (hI : Inv21 s L VC S) :
    Inv21 s L2 VC S := by
  have eC := (two_legs L L1 L2 ui i vi u vo o uo vc VC eff out (ind CRIME) S hT1 hT2 hU hD hS hvi hvo).1
  have eF := (two_legs L L1 L2 ui i vi u vo o uo vc VC eff out (ind FRAUD) S hT1 hT2 hU hD hS hvi hvo).1
  have eP := (two_legs L L1 L2 ui i vi u vo o uo vc VC eff out (ind PROFIT) S hT1 hT2 hU hD hS hvi hvo).1
  have h1 := crime_ne_fraud; have h2 := crime_ne_profit; have h3 := fraud_ne_profit
  unfold Inv21 InvN at *
  unfold convSpec at hspec
  split_ifs at hspec with ha hio hcf hd hp hm <;> simp at hspec <;> subst hspec
  · -- ZIG/ZAG → MOTION: out = eff / 100
    have hdiv : 100 * (eff / 100) ≤ eff := Nat.mul_div_le eff 100
    rcases hcf with ⟨rfl | rfl, rfl⟩ <;>
    by_cases ho : (L uo).owner = VC <;>
    simp [ind, ho, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] at eC eF eP <;> omega
  · -- MOTION → ZIG/ZAG: out = eff × 100
    rcases hp with ⟨rfl, rfl | rfl⟩ <;>
    by_cases ho : (L uo).owner = VC <;>
    simp [ind, ho, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3] at eC eF eP <;> omega

/-- Assumption EXT21: any step that is not a vault conversion never lowers the vault's balance of
    any of the three mints, never raises a mint's circulating amount (no mint authority: burns
    and transfers only), and leaves the vault's accounts without a delegate. See the file
    header for why each holds. -/
def ExtStep (VC : Pubkey) (S : Finset Pubkey) (s : Pubkey → Int) (L : Ledger) (s' : Pubkey → Int)
    (L' : Ledger) : Prop :=
  (∀ m, m = CRIME ∨ m = FRAUD ∨ m = PROFIT →
    Hold L VC (ind m) S ≤ Hold L' VC (ind m) S ∧
    s' m - Hold L' VC (ind m) S ≤ s m - Hold L VC (ind m) S) ∧
  (NoDelegate L VC → NoDelegate L' VC)

theorem ext_keeps_inv21 (VC : Pubkey) (S : Finset Pubkey) (s s' : Pubkey → Int) (L L' : Ledger)
    (hE : ExtStep VC S s L s' L') (hI : Inv21 s L VC S) : Inv21 s' L' VC S := by
  obtain ⟨hC, hC'⟩ := hE.1 CRIME (Or.inl rfl)
  obtain ⟨hF, hF'⟩ := hE.1 FRAUD (Or.inr (Or.inl rfl))
  obtain ⟨hP, hP'⟩ := hE.1 PROFIT (Or.inr (Or.inr rfl))
  unfold Inv21 InvN at *
  omega

/-- A vault conversion as the ledger sees it: the spec allows it, its two legs are Token-2022
    transfers (T22V), and the Anchor checks hold (the vault's token accounts are owned by the
    vault PDA; the signer is not the PDA). `S` lists the vault's accounts. -/
def ConvStep (VC : Pubkey) (S : Finset Pubkey) (s : Pubkey → Int) (L : Ledger) (s' : Pubkey → Int)
    (L' : Ledger) : Prop :=
  s' = s ∧ Covers L VC S ∧ ∃ L1 ui i vi u vo o uo vc eff out,
    convSpec i o eff = some out ∧ TransferOk L L1 ui i vi u eff ∧ TransferOk L1 L' vo o uo vc out ∧
    u ≠ VC ∧ (L vi).owner = VC ∧ (L vo).owner = VC

/-- Every successful live `convert` is a `ConvStep`, given T22V for its two CPIs. -/
theorem convert_is_step (ctx ctx' : ConvCtx) (a : U64)
    (h : instructions.convert.handler ctx a = ok (.Ok (), ctx'))
    (VC : Pubkey) (S : Finset Pubkey) (s : Pubkey → Int) (L L' : Ledger)
    (hU : ctx.accounts.user.info.key ≠ VC) (hS : Covers L VC S)
    (hvi : (L ctx.accounts.vault_input.info.key).owner = VC)
    (hvo : (L ctx.accounts.vault_output.info.key).owner = VC) :
    ∃ out hin hout, T1 ctx a hin = ok (.Ok ()) ∧ T2 ctx out hout = ok (.Ok ()) ∧
      ∀ L1, TransferOk L L1 ctx.accounts.user_input_account.info.key ctx.accounts.input_mint.info.key
          ctx.accounts.vault_input.info.key ctx.accounts.user.info.key a.val →
       TransferOk L1 L' ctx.accounts.vault_output.info.key ctx.accounts.output_mint.info.key
          ctx.accounts.user_output_account.info.key ctx.accounts.vault_config.info.key out.val →
       ConvStep VC S s L s L' := by
  obtain ⟨out, hin, hout, hco, h1, h2, -⟩ := convert_ok_inv ctx ctx' a h
  exact ⟨out, hin, hout, h1, h2, fun L1 hT1 hT2 =>
    ⟨rfl, hS, L1, _, _, _, _, _, _, _, _, _, _, spec_of_ok _ _ _ _ hco, hT1, hT2, hU, hvi, hvo⟩⟩

/-- Every successful live `convert_v2` is a `ConvStep`, given T22V for its two CPIs. -/
theorem convert_v2_is_step (ctx ctx' : ConvCtx) (a minOut pre : U64)
    (h : instructions.convert_v2.handler ctx a minOut pre = ok (.Ok (), ctx'))
    (VC : Pubkey) (S : Finset Pubkey) (s : Pubkey → Int) (L L' : Ledger)
    (hU : ctx.accounts.user.info.key ≠ VC) (hS : Covers L VC S)
    (hvi : (L ctx.accounts.vault_input.info.key).owner = VC)
    (hvo : (L ctx.accounts.vault_output.info.key).owner = VC) :
    ∃ eff out hin hout, T1 ctx eff hin = ok (.Ok ()) ∧ T2 ctx out hout = ok (.Ok ()) ∧
      ∀ L1, TransferOk L L1 ctx.accounts.user_input_account.info.key ctx.accounts.input_mint.info.key
          ctx.accounts.vault_input.info.key ctx.accounts.user.info.key eff.val →
       TransferOk L1 L' ctx.accounts.vault_output.info.key ctx.accounts.output_mint.info.key
          ctx.accounts.user_output_account.info.key ctx.accounts.vault_config.info.key out.val →
       ConvStep VC S s L s L' := by
  obtain ⟨-, eff, out, hin, hout, -, -, -, -, hco, h1, h2, -⟩ := convert_v2_ok_inv ctx ctx' a minOut pre h
  exact ⟨eff, out, hin, hout, h1, h2, fun L1 hT1 hT2 =>
    ⟨rfl, hS, L1, _, _, _, _, _, _, _, _, _, _, spec_of_ok _ _ _ _ hco, hT1, hT2, hU, hvi, hvo⟩⟩

/-- One step of the world: a vault conversion or anything else (EXT21). -/
def Step21 (VC : Pubkey) (S : Finset Pubkey) (x y : (Pubkey → Int) × Ledger) : Prop :=
  ConvStep VC S x.1 x.2 y.1 y.2 ∨ ExtStep VC S x.1 x.2 y.1 y.2

/-- Target 21 over any run: from a state where both inequalities hold and the vault's accounts
    have no delegate, every sequence of vault conversions and other steps keeps both. -/
theorem inv21_forever (VC : Pubkey) (S : Finset Pubkey) (x y : (Pubkey → Int) × Ledger)
    (hrun : Relation.ReflTransGen (Step21 VC S) x y)
    (h0 : Inv21 x.1 x.2 VC S ∧ NoDelegate x.2 VC) : Inv21 y.1 y.2 VC S ∧ NoDelegate y.2 VC := by
  induction hrun with
  | refl => exact h0
  | tail _ hst ih =>
    obtain ⟨hI, hD⟩ := ih
    rcases hst with ⟨hs, hS, L1, ui, i, vi, u, vo, o, uo, vc, eff, out, hspec, hT1, hT2, hU, hvi, hvo⟩ | hE
    · refine ⟨?_, (two_legs _ L1 _ ui i vi u vo o uo vc VC eff out (ind CRIME) S hT1 hT2 hU hD hS hvi
        hvo).2.2⟩
      rw [hs]
      exact conv_keeps_inv21 _ _ L1 _ ui i vi u vo o uo vc VC eff out S hspec hT1 hT2 hU hD hS hvi hvo hI
    · exact ⟨ext_keeps_inv21 VC S _ _ _ _ hE hI, hE.2 hD⟩

/-- Target 21, base case: mainnet, one finalized read at slot 481568474 (2026-12-14,
    `getMultipleAccounts`). Supplies (raw, 6 decimals): ZIG 963139457978855, ZAG 963983216616363,
    MOTION 19977882651205. The vault PDA `8vFpSBnC…` owns exactly one account per mint
    (`getTokenAccountsByOwner`, slot 481568393; a fourth account holds an unrelated mint):
    ZIG `Gh9QHMY3…` 826637336094320, ZAG `DLciB9t3…` 832086889067471, MOTION `DBMaWgfU…`
    3912756752353; none has a delegate. (a) 1658724225161791 ≥ 1606512589885200;
    (b) 391275675235300 ≥ 268398449433427. -/
theorem base_case_mainnet :
    InvN 963139457978855 963983216616363 19977882651205
      826637336094320 832086889067471 3912756752353 := by
  unfold InvN; norm_num

end FffProofs.Vault
