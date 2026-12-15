/- The three mint constants of the live vault (`constants.rs`), decoded: `crime_mint()`,
   `fraud_mint()` and `profit_mint()` evaluate to the mainnet ZIG, ZAG and MOTION mints, which
   are pairwise distinct. So `compute_output` is `compute_output_with_mints` at these keys.
   The byte lists were computed by a separate base58 decoder (Python) and checked here by
   kernel evaluation of the fill `b58DecodeL` (FffVault/FunsExternal.lean), which they also
   cross-check. CRIME and FRAUD equal the AMM's `FffProofs.Amm.CRIME`/`FRAUD`. -/
import FffVault.Funs
import FffProofs.VaultB58
open Aeneas Aeneas.Std Result fff_vault
namespace FffProofs.Vault

/-- constants::crime_mint() (ZIG) = `cRiMEhAxoDhcEuh3Yf7Z2QkXUXUMKbakhcVqmDsqPXc`. -/
def CRIME : anchor_lang.Pubkey := Array.make 32#usize [9#u8, 19#u8, 69#u8, 115#u8, 173#u8, 101#u8, 170#u8, 214#u8, 136#u8, 227#u8, 165#u8, 157#u8, 186#u8, 193#u8, 2#u8, 46#u8, 169#u8, 21#u8, 47#u8, 62#u8, 100#u8, 230#u8, 117#u8, 60#u8, 108#u8, 139#u8, 143#u8, 76#u8, 136#u8, 216#u8, 93#u8, 39#u8] (by simp)

theorem crime_lit : "cRiMEhAxoDhcEuh3Yf7Z2QkXUXUMKbakhcVqmDsqPXc".toByteArray.toList = [99, 82, 105, 77, 69, 104, 65, 120, 111, 68, 104, 99, 69, 117, 104, 51, 89, 102, 55, 90, 50, 81, 107, 88, 85, 88, 85, 77, 75, 98, 97, 107, 104, 99, 86, 113, 109, 68, 115, 113, 80, 88, 99] := by
  rw [show "cRiMEhAxoDhcEuh3Yf7Z2QkXUXUMKbakhcVqmDsqPXc" = String.ofList "cRiMEhAxoDhcEuh3Yf7Z2QkXUXUMKbakhcVqmDsqPXc".toList from rfl, String.toByteArray_ofList,
    FffProofs.VaultB58.toList_eq]
  simp [List.utf8Encode, String.utf8EncodeChar, List.data_toByteArray]

theorem crime_val (h) : (toStr "cRiMEhAxoDhcEuh3Yf7Z2QkXUXUMKbakhcVqmDsqPXc" h).val = [99#u8, 82#u8, 105#u8, 77#u8, 69#u8, 104#u8, 65#u8, 120#u8, 111#u8, 68#u8, 104#u8, 99#u8, 69#u8, 117#u8, 104#u8, 51#u8, 89#u8, 102#u8, 55#u8, 90#u8, 50#u8, 81#u8, 107#u8, 88#u8, 85#u8, 88#u8, 85#u8, 77#u8, 75#u8, 98#u8, 97#u8, 107#u8, 104#u8, 99#u8, 86#u8, 113#u8, 109#u8, 68#u8, 115#u8, 113#u8, 80#u8, 88#u8, 99#u8] := by
  unfold toStr; simp only [crime_lit]; rfl

set_option maxRecDepth 100000 in
theorem crime_dec : b58DecodeL [99#u8, 82#u8, 105#u8, 77#u8, 69#u8, 104#u8, 65#u8, 120#u8, 111#u8, 68#u8, 104#u8, 99#u8, 69#u8, 117#u8, 104#u8, 51#u8, 89#u8, 102#u8, 55#u8, 90#u8, 50#u8, 81#u8, 107#u8, 88#u8, 85#u8, 88#u8, 85#u8, 77#u8, 75#u8, 98#u8, 97#u8, 107#u8, 104#u8, 99#u8, 86#u8, 113#u8, 109#u8, 68#u8, 115#u8, 113#u8, 80#u8, 88#u8, 99#u8] = some CRIME := by decide

/-- constants::fraud_mint() (ZAG) = `FraUdp6YhtVJYPxC2w255yAbpTsPqd8Bfhy9rC56jau5`. -/
def FRAUD : anchor_lang.Pubkey := Array.make 32#usize [220#u8, 182#u8, 237#u8, 182#u8, 158#u8, 108#u8, 85#u8, 104#u8, 64#u8, 27#u8, 92#u8, 190#u8, 78#u8, 243#u8, 159#u8, 179#u8, 73#u8, 242#u8, 138#u8, 33#u8, 96#u8, 10#u8, 243#u8, 255#u8, 101#u8, 112#u8, 198#u8, 78#u8, 196#u8, 21#u8, 143#u8, 16#u8] (by simp)

theorem fraud_lit : "FraUdp6YhtVJYPxC2w255yAbpTsPqd8Bfhy9rC56jau5".toByteArray.toList = [70, 114, 97, 85, 100, 112, 54, 89, 104, 116, 86, 74, 89, 80, 120, 67, 50, 119, 50, 53, 53, 121, 65, 98, 112, 84, 115, 80, 113, 100, 56, 66, 102, 104, 121, 57, 114, 67, 53, 54, 106, 97, 117, 53] := by
  rw [show "FraUdp6YhtVJYPxC2w255yAbpTsPqd8Bfhy9rC56jau5" = String.ofList "FraUdp6YhtVJYPxC2w255yAbpTsPqd8Bfhy9rC56jau5".toList from rfl, String.toByteArray_ofList,
    FffProofs.VaultB58.toList_eq]
  simp [List.utf8Encode, String.utf8EncodeChar, List.data_toByteArray]

theorem fraud_val (h) : (toStr "FraUdp6YhtVJYPxC2w255yAbpTsPqd8Bfhy9rC56jau5" h).val = [70#u8, 114#u8, 97#u8, 85#u8, 100#u8, 112#u8, 54#u8, 89#u8, 104#u8, 116#u8, 86#u8, 74#u8, 89#u8, 80#u8, 120#u8, 67#u8, 50#u8, 119#u8, 50#u8, 53#u8, 53#u8, 121#u8, 65#u8, 98#u8, 112#u8, 84#u8, 115#u8, 80#u8, 113#u8, 100#u8, 56#u8, 66#u8, 102#u8, 104#u8, 121#u8, 57#u8, 114#u8, 67#u8, 53#u8, 54#u8, 106#u8, 97#u8, 117#u8, 53#u8] := by
  unfold toStr; simp only [fraud_lit]; rfl

set_option maxRecDepth 100000 in
theorem fraud_dec : b58DecodeL [70#u8, 114#u8, 97#u8, 85#u8, 100#u8, 112#u8, 54#u8, 89#u8, 104#u8, 116#u8, 86#u8, 74#u8, 89#u8, 80#u8, 120#u8, 67#u8, 50#u8, 119#u8, 50#u8, 53#u8, 53#u8, 121#u8, 65#u8, 98#u8, 112#u8, 84#u8, 115#u8, 80#u8, 113#u8, 100#u8, 56#u8, 66#u8, 102#u8, 104#u8, 121#u8, 57#u8, 114#u8, 67#u8, 53#u8, 54#u8, 106#u8, 97#u8, 117#u8, 53#u8] = some FRAUD := by decide

/-- constants::profit_mint() (MOTION) = `pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR`. -/
def PROFIT : anchor_lang.Pubkey := Array.make 32#usize [12#u8, 38#u8, 86#u8, 44#u8, 251#u8, 238#u8, 253#u8, 162#u8, 240#u8, 140#u8, 94#u8, 68#u8, 79#u8, 173#u8, 75#u8, 100#u8, 165#u8, 114#u8, 15#u8, 95#u8, 9#u8, 139#u8, 209#u8, 211#u8, 120#u8, 234#u8, 82#u8, 64#u8, 241#u8, 171#u8, 52#u8, 72#u8] (by simp)

theorem profit_lit : "pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR".toByteArray.toList = [112, 82, 111, 70, 105, 84, 106, 51, 54, 104, 97, 82, 68, 53, 115, 71, 50, 78, 101, 113, 105, 98, 57, 75, 111, 83, 114, 116, 100, 89, 77, 71, 114, 77, 55, 83, 69, 107, 90, 101, 116, 102, 82] := by
  rw [show "pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR" = String.ofList "pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR".toList from rfl, String.toByteArray_ofList,
    FffProofs.VaultB58.toList_eq]
  simp [List.utf8Encode, String.utf8EncodeChar, List.data_toByteArray]

theorem profit_val (h) : (toStr "pRoFiTj36haRD5sG2Neqib9KoSrtdYMGrM7SEkZetfR" h).val = [112#u8, 82#u8, 111#u8, 70#u8, 105#u8, 84#u8, 106#u8, 51#u8, 54#u8, 104#u8, 97#u8, 82#u8, 68#u8, 53#u8, 115#u8, 71#u8, 50#u8, 78#u8, 101#u8, 113#u8, 105#u8, 98#u8, 57#u8, 75#u8, 111#u8, 83#u8, 114#u8, 116#u8, 100#u8, 89#u8, 77#u8, 71#u8, 114#u8, 77#u8, 55#u8, 83#u8, 69#u8, 107#u8, 90#u8, 101#u8, 116#u8, 102#u8, 82#u8] := by
  unfold toStr; simp only [profit_lit]; rfl

set_option maxRecDepth 100000 in
theorem profit_dec : b58DecodeL [112#u8, 82#u8, 111#u8, 70#u8, 105#u8, 84#u8, 106#u8, 51#u8, 54#u8, 104#u8, 97#u8, 82#u8, 68#u8, 53#u8, 115#u8, 71#u8, 50#u8, 78#u8, 101#u8, 113#u8, 105#u8, 98#u8, 57#u8, 75#u8, 111#u8, 83#u8, 114#u8, 116#u8, 100#u8, 89#u8, 77#u8, 71#u8, 114#u8, 77#u8, 55#u8, 83#u8, 69#u8, 107#u8, 90#u8, 101#u8, 116#u8, 102#u8, 82#u8] = some PROFIT := by decide

theorem crime_mint_eq : constants.crime_mint = ok CRIME := by
  unfold constants.crime_mint anchor_lang.Pubkey.Insts.CoreStrTraitsFromStrTuple.from_str b58Decode
  rw [crime_val, crime_dec]; simp [core.result.Result.unwrap]

theorem fraud_mint_eq : constants.fraud_mint = ok FRAUD := by
  unfold constants.fraud_mint anchor_lang.Pubkey.Insts.CoreStrTraitsFromStrTuple.from_str b58Decode
  rw [fraud_val, fraud_dec]; simp [core.result.Result.unwrap]

theorem profit_mint_eq : constants.profit_mint = ok PROFIT := by
  unfold constants.profit_mint anchor_lang.Pubkey.Insts.CoreStrTraitsFromStrTuple.from_str b58Decode
  rw [profit_val, profit_dec]; simp [core.result.Result.unwrap]

theorem crime_ne_fraud : CRIME ≠ FRAUD := by decide
theorem crime_ne_profit : CRIME ≠ PROFIT := by decide
theorem fraud_ne_profit : FRAUD ≠ PROFIT := by decide

/-- `compute_output` is `compute_output_with_mints` at the three mainnet mints. -/
theorem compute_output_eq (i o : anchor_lang.Pubkey) (a : U64) :
    instructions.convert.compute_output i o a =
      instructions.convert.compute_output_with_mints i o a CRIME FRAUD PROFIT := by
  unfold instructions.convert.compute_output
  simp [crime_mint_eq, fraud_mint_eq, profit_mint_eq]

end FffProofs.Vault
