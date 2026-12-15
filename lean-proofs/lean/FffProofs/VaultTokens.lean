import FffProofs.VaultHandlers
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Aeneas Aeneas.Std Result fff_vault
namespace FffProofs.Vault

/-- One token account, as far as the proofs need it. -/
structure TokAcct where
  mint : Pubkey
  owner : Pubkey
  delegate : Option Pubkey
  amount : Nat

/-- Every token account, by address. -/
abbrev Ledger := Pubkey → TokAcct

/-- Assumption T22V: a successful Token-2022 `transfer_checked` of `amt` from `src` to `dst`.

    T22V also carries a WIRING assumption about the vault's own live helper
    `helpers::hook_helper::transfer_t22_checked` (gap V13), which the model leaves opaque because
    Aeneas cannot translate its two account-copy loops ("Could not match the contexts", the same
    limit as the AMM's copy, gap A32). The handler theorems pin the helper's ARGUMENTS
    (`convert_ok_inv`, `convert_v2_ok_inv`: from, mint, to, authority, amount, decimals), but that
    a successful helper call means Token-2022 ran `transfer_checked` with exactly those arguments
    is assumed, not proven: i.e. that the helper passes from/mint/to/authority/amount/decimals
    through unchanged to `spl_token_2022::instruction::transfer_checked`, invokes the program it
    was given, and returns Ok only if that CPI succeeded. Reading the byte-identical source
    (hook_helper.rs:23-81) it does, and it also refuses a non-Token-2022 program id and a zero
    amount; neither check is used by any theorem. -/
def TransferOk (L L' : Ledger) (src mint dst auth : Pubkey) (amt : Nat) : Prop :=
  (L src).mint = mint ∧ (L dst).mint = mint ∧ amt ≤ (L src).amount ∧
  (auth = (L src).owner ∨ (L src).delegate = some auth) ∧
  (∀ k, (L' k).mint = (L k).mint ∧ (L' k).owner = (L k).owner) ∧
  (∀ k, (L' k).delegate = (L k).delegate ∨ (k = src ∧ (L' k).delegate = none)) ∧
  (∀ k, (L' k).amount =
    if src = dst then (L k).amount
    else if k = src then (L k).amount - amt
    else if k = dst then (L k).amount + amt
    else (L k).amount)

/-- The weighted balance the vault (owner `VC`) holds in account `k`. -/
def val (L : Ledger) (VC : Pubkey) (w : Pubkey → Nat) (k : Pubkey) : Nat :=
  if (L k).owner = VC then w (L k).mint * (L k).amount else 0

/-- The vault's weighted holdings over the account list `S`. -/
def Hold (L : Ledger) (VC : Pubkey) (w : Pubkey → Nat) (S : Finset Pubkey) : Nat :=
  ∑ k ∈ S, val L VC w k

/-- `S` lists every account the vault owns. -/
def Covers (L : Ledger) (VC : Pubkey) (S : Finset Pubkey) : Prop := ∀ k, (L k).owner = VC → k ∈ S

theorem sum_two (S : Finset Pubkey) (f g : Pubkey → Nat) (a b : Pubkey) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hfg : ∀ k, k ≠ a → k ≠ b → g k = f k) :
    (∑ k ∈ S, g k) + f a + f b = (∑ k ∈ S, f k) + g a + g b := by
  have hb' : b ∈ S.erase a := Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩
  rw [← Finset.add_sum_erase S g ha, ← Finset.add_sum_erase S f ha,
    ← Finset.add_sum_erase _ g hb', ← Finset.add_sum_erase _ f hb']
  have : ∑ k ∈ (S.erase a).erase b, g k = ∑ k ∈ (S.erase a).erase b, f k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase] at hk
    exact hfg k hk.2.1 hk.1
  rw [this]; omega

theorem hold_insert (L : Ledger) (VC : Pubkey) (w : Pubkey → Nat) (S : Finset Pubkey) (k : Pubkey)
    (hS : Covers L VC S) : Hold L VC w (insert k S) = Hold L VC w S := by
  by_cases hk : k ∈ S
  · rw [Finset.insert_eq_of_mem hk]
  · unfold Hold; rw [Finset.sum_insert hk]
    have : (L k).owner ≠ VC := fun h => hk (hS k h)
    simp [val, this]

/-- One Token-2022 transfer, seen from the vault's holdings: the weighted holdings move by the
    amount times the mint's weight, out if the source is the vault's and in if the destination
    is (a transfer between two vault accounts, or to itself, changes nothing). -/
theorem transfer_hold (L L' : Ledger) (src m dst auth : Pubkey) (amt : Nat) (VC : Pubkey)
    (w : Pubkey → Nat) (S : Finset Pubkey) (hT : TransferOk L L' src m dst auth amt)
    (hS : Covers L VC S) :
    Hold L' VC w S + (if (L src).owner = VC ∧ src ≠ dst then w m * amt else 0) =
      Hold L VC w S + (if (L dst).owner = VC ∧ src ≠ dst then w m * amt else 0) := by
  obtain ⟨hms, hmd, hle, -, hmo, -, hamt⟩ := hT
  have hS' : Covers L' VC S := fun k hk => hS k (by rw [← (hmo k).2]; exact hk)
  by_cases hsd : src = dst
  · have : Hold L' VC w S = Hold L VC w S := by
      apply Finset.sum_congr rfl; intro k _
      simp only [val, (hmo k).1, (hmo k).2, hamt k, if_pos hsd]
    simp [this, hsd]
  rw [← hold_insert L VC w S dst hS, ← hold_insert L VC w _ src (fun k hk => Finset.mem_insert_of_mem (hS k hk)),
    ← hold_insert L' VC w S dst hS', ← hold_insert L' VC w _ src (fun k hk => Finset.mem_insert_of_mem (hS' k hk))]
  have key := sum_two (insert src (insert dst S)) (val L VC w) (val L' VC w) src dst
    (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hsd
    (fun k h1 h2 => by simp only [val, (hmo k).1, (hmo k).2, hamt k, if_neg hsd, if_neg h1, if_neg h2])
  unfold Hold
  have e1 : val L' VC w src = if (L src).owner = VC then w m * ((L src).amount - amt) else 0 := by
    simp [val, (hmo src).1, (hmo src).2, hamt src, hsd, hms]
  have e2 : val L' VC w dst = if (L dst).owner = VC then w m * ((L dst).amount + amt) else 0 := by
    simp [val, (hmo dst).1, (hmo dst).2, hamt dst, hsd, Ne.symm hsd, hmd]
  have e3 : val L VC w src = if (L src).owner = VC then w m * (L src).amount else 0 := by
    simp only [val, hms]
  have e4 : val L VC w dst = if (L dst).owner = VC then w m * (L dst).amount else 0 := by
    simp only [val, hmd]
  rw [e1, e2, e3, e4] at key
  have hm : w m * ((L src).amount - amt) + w m * amt = w m * (L src).amount := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hsd' : (src ≠ dst) = True := by simp [hsd]
  simp only [hsd', and_true]
  split_ifs at key ⊢ <;> (try simp only [Nat.mul_add] at key ⊢) <;> omega

/-- No account the vault owns has a delegate. -/
def NoDelegate (L : Ledger) (VC : Pubkey) : Prop := ∀ k, (L k).owner = VC → (L k).delegate = none

/-- A conversion's two legs (user → vault signed by the user, then vault → anyone signed by the
    vault PDA), seen from the vault's weighted holdings: in by `w(input mint) × eff`, out by
    `w(output mint) × out` unless the output account is itself one of the vault's. Owners never
    change, and the vault's accounts still have no delegate. -/
theorem two_legs (L L1 L2 : Ledger) (ui mi vi u vo mo uo vc VC : Pubkey) (eff out : Nat)
    (w : Pubkey → Nat) (S : Finset Pubkey)
    (hT1 : TransferOk L L1 ui mi vi u eff) (hT2 : TransferOk L1 L2 vo mo uo vc out)
    (hU : u ≠ VC) (hD : NoDelegate L VC) (hS : Covers L VC S)
    (hvi : (L vi).owner = VC) (hvo : (L vo).owner = VC) :
    Hold L2 VC w S + (if (L uo).owner = VC then 0 else w mo * out) = Hold L VC w S + w mi * eff ∧
    (∀ k, (L2 k).owner = (L k).owner) ∧ NoDelegate L2 VC := by
  have hui : (L ui).owner ≠ VC := by
    intro ho
    rcases hT1.2.2.2.1 with h | h
    · exact hU (h.trans ho)
    · rw [hD ui ho] at h; cases h
  have hne1 : ui ≠ vi := fun h => hui (h ▸ hvi)
  have h1 := transfer_hold L L1 ui mi vi u eff VC w S hT1 hS
  simp only [hui, hvi, false_and, if_false, true_and, ne_eq, hne1, not_false_eq_true, if_true,
    Nat.add_zero] at h1
  have ho1 : ∀ k, (L1 k).owner = (L k).owner := fun k => (hT1.2.2.2.2.1 k).2
  have ho2 : ∀ k, (L2 k).owner = (L1 k).owner := fun k => (hT2.2.2.2.2.1 k).2
  have hS1 : Covers L1 VC S := fun k hk => hS k (by rw [← ho1 k]; exact hk)
  have h2 := transfer_hold L1 L2 vo mo uo vc out VC w S hT2 hS1
  rw [ho1 vo, hvo, ho1 uo] at h2
  refine ⟨?_, fun k => (ho2 k).trans (ho1 k), ?_⟩
  · by_cases huo : (L uo).owner = VC
    · simp only [huo, true_and, if_true, Nat.add_zero] at h2 ⊢
      omega
    · have hne2 : vo ≠ uo := fun h => huo (h ▸ hvo)
      simp only [huo, false_and, if_false, true_and, hne2, ne_eq, not_false_eq_true, if_true,
        Nat.add_zero] at h2 ⊢
      omega
  · intro k hk
    have hk1 : (L1 k).owner = VC := by rw [← ho2 k]; exact hk
    have hk0 : (L k).owner = VC := by rw [← ho1 k]; exact hk1
    have hd1 : (L1 k).delegate = none := by
      rcases hT1.2.2.2.2.2.1 k with h | ⟨-, h⟩
      · rw [h, hD k hk0]
      · exact h
    rcases hT2.2.2.2.2.2.1 k with h | ⟨-, h⟩
    · rw [h, hd1]
    · exact h

end FffProofs.Vault
