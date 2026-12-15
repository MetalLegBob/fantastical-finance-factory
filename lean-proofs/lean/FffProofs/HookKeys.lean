/- The transfer-hook program id the live `is_whitelisted` derives whitelist PDAs under
   (`fff_hook::ID`, `CiQPQrmQh6BPhb9k7dFnsEs5gKPgdrvNKFc5xie5xVGd`), decoded by the fill H7 and
   checked against an independent base58 decoder, as VaultKeys.lean does for the mints. -/
import FffHook.Funs
import FffProofs.VaultB58
open Aeneas Aeneas.Std Result fff_hook
namespace FffProofs.Hook

/-- fff_hook::ID (the hook program) = `CiQPQrmQh6BPhb9k7dFnsEs5gKPgdrvNKFc5xie5xVGd`. -/
def HOOK : anchor_lang.Pubkey := Array.make 32#usize [174#u8, 11#u8, 207#u8, 252#u8, 211#u8, 113#u8, 63#u8, 236#u8, 103#u8, 69#u8, 51#u8, 40#u8, 94#u8, 95#u8, 95#u8, 12#u8, 145#u8, 13#u8, 103#u8, 229#u8, 16#u8, 95#u8, 156#u8, 216#u8, 241#u8, 31#u8, 106#u8, 215#u8, 48#u8, 236#u8, 18#u8, 50#u8] (by simp)

theorem hook_lit : "CiQPQrmQh6BPhb9k7dFnsEs5gKPgdrvNKFc5xie5xVGd".toByteArray.toList = [67, 105, 81, 80, 81, 114, 109, 81, 104, 54, 66, 80, 104, 98, 57, 107, 55, 100, 70, 110, 115, 69, 115, 53, 103, 75, 80, 103, 100, 114, 118, 78, 75, 70, 99, 53, 120, 105, 101, 53, 120, 86, 71, 100] := by
  rw [show "CiQPQrmQh6BPhb9k7dFnsEs5gKPgdrvNKFc5xie5xVGd" = String.ofList "CiQPQrmQh6BPhb9k7dFnsEs5gKPgdrvNKFc5xie5xVGd".toList from rfl, String.toByteArray_ofList,
    FffProofs.VaultB58.toList_eq]
  simp [List.utf8Encode, String.utf8EncodeChar, List.data_toByteArray]

theorem hook_val (h) : (toStr "CiQPQrmQh6BPhb9k7dFnsEs5gKPgdrvNKFc5xie5xVGd" h).val = [67#u8, 105#u8, 81#u8, 80#u8, 81#u8, 114#u8, 109#u8, 81#u8, 104#u8, 54#u8, 66#u8, 80#u8, 104#u8, 98#u8, 57#u8, 107#u8, 55#u8, 100#u8, 70#u8, 110#u8, 115#u8, 69#u8, 115#u8, 53#u8, 103#u8, 75#u8, 80#u8, 103#u8, 100#u8, 114#u8, 118#u8, 78#u8, 75#u8, 70#u8, 99#u8, 53#u8, 120#u8, 105#u8, 101#u8, 53#u8, 120#u8, 86#u8, 71#u8, 100#u8] := by
  unfold toStr; simp only [hook_lit]; rfl

set_option maxRecDepth 100000 in
theorem hook_dec : b58DecodeL [67#u8, 105#u8, 81#u8, 80#u8, 81#u8, 114#u8, 109#u8, 81#u8, 104#u8, 54#u8, 66#u8, 80#u8, 104#u8, 98#u8, 57#u8, 107#u8, 55#u8, 100#u8, 70#u8, 110#u8, 115#u8, 69#u8, 115#u8, 53#u8, 103#u8, 75#u8, 80#u8, 103#u8, 100#u8, 114#u8, 118#u8, 78#u8, 75#u8, 70#u8, 99#u8, 53#u8, 120#u8, 105#u8, 101#u8, 53#u8, 120#u8, 86#u8, 71#u8, 100#u8] = some HOOK := by decide

theorem id_eq : ID = ok HOOK := by
  unfold ID anchor_lang.__pubkey_from_str
  rw [hook_val, hook_dec]

/-- The Token-2022 program id, as the fill H20 spells it. -/
def T22 : anchor_lang.Pubkey := Array.make 32#usize [6#u8, 221#u8, 246#u8, 225#u8, 238#u8, 117#u8,
  143#u8, 222#u8, 24#u8, 66#u8, 93#u8, 188#u8, 228#u8, 108#u8, 205#u8, 218#u8, 182#u8, 26#u8, 252#u8,
  77#u8, 131#u8, 185#u8, 13#u8, 39#u8, 254#u8, 189#u8, 249#u8, 40#u8, 216#u8, 161#u8, 139#u8, 252#u8]

theorem t22_eq : spl_token_2022.id = ok T22 := rfl

end FffProofs.Hook
