/- Kernel-checkable bytes of a string literal, for the base58 `pubkey` constants of the vault and
   hook models (the fills b58DecodeL in FffVault/FunsExternal.lean and FffHook/FunsExternal.lean).

   `String.toByteArray` and `ByteArray.toList` are defined by well-founded recursion, so neither
   `rfl` nor `decide` can evaluate them. `toList_eq` replaces `ByteArray.toList` by the list under
   the array; after that, `simp` turns a literal into its explicit UTF-8 bytes. -/
import Aeneas
namespace FffProofs.VaultB58

theorem size_eq (bs : ByteArray) : bs.size = bs.data.toList.length := by
  simp only [Array.length_toList, ByteArray.size_data]

theorem loop_eq (bs : ByteArray) : ∀ n i r, bs.size - i = n → i ≤ bs.size →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro n
  induction n with
  | zero =>
    intro i r h hi
    have : i = bs.size := by omega
    subst this
    rw [ByteArray.toList.loop.eq_1, if_neg (Nat.lt_irrefl _),
      List.drop_eq_nil_of_le (by rw [size_eq]), List.append_nil]
  | succ n ih =>
    intro i r h hi
    rw [ByteArray.toList.loop.eq_1]
    have hlt : i < bs.size := by omega
    rw [if_pos hlt, ih (i+1) _ (by omega) (by omega), List.reverse_cons, List.append_assoc]
    congr 1
    have hl : i < bs.data.toList.length := by rw [← size_eq]; exact hlt
    rw [List.drop_eq_getElem_cons hl]
    have hd : i < bs.data.size := by simpa using hlt
    simp only [ByteArray.get!, getElem!_pos bs.data i hd, Array.getElem_toList]; rfl

/-- `ByteArray.toList` is the list under the array. -/
theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList; rw [loop_eq bs _ 0 [] rfl (Nat.zero_le _)]; simp

end FffProofs.VaultB58
