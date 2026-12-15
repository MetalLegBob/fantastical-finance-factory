/- Target 100 (batch layout), part 1: a byte model of Anchor's Borsh account layout.

   An Anchor `#[account]` (non-zero-copy) account is the 8-byte discriminator followed by the
   Borsh encoding of the struct: the fields in declaration order, integers little-endian, `bool`
   as one byte (0/1), `Pubkey` and `[u8; N]` as their raw bytes, a fieldless enum as its one-byte
   variant index. No padding (`#[repr(C)]` does not affect Borsh).

   The field encoders below are built from Aeneas' own `to_le_bytes` (the same library that gives
   the live readers' `from_le_bytes`), so the round-trip lemma `u64_le_roundtrip` links the two.
   ASSUMPTION BORSH (docs/batch-layout.md): Anchor/Borsh serialisation is exactly this encoding,
   and Borsh deserialisation of bytes that are the encoding of `m` gives back `m`. -/
import Aeneas
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace FffProofs.Layout

abbrev Bytes := List U8

def eU8 (x : U8) : Bytes := [x]
def eU16 (x : U16) : Bytes := (core.num.U16.to_le_bytes x).val
def eU32 (x : U32) : Bytes := (core.num.U32.to_le_bytes x).val
def eU64 (x : U64) : Bytes := (core.num.U64.to_le_bytes x).val
def eU128 (x : U128) : Bytes := (core.num.U128.to_le_bytes x).val
def eI64 (x : I64) : Bytes := (core.num.I64.to_le_bytes x).val
def eBool (b : Bool) : Bytes := [if b then 1#u8 else 0#u8]
/-- `Pubkey` and `[u8; N]`: the raw bytes. -/
def eArr {n : Usize} (a : Std.Array U8 n) : Bytes := a.val

@[simp] theorem eU8_len (x : U8) : (eU8 x).length = 1 := rfl
@[simp] theorem eU16_len (x : U16) : (eU16 x).length = 2 := by simp [eU16]
@[simp] theorem eU32_len (x : U32) : (eU32 x).length = 4 := by simp [eU32]
@[simp] theorem eU64_len (x : U64) : (eU64 x).length = 8 := by simp [eU64]
@[simp] theorem eU128_len (x : U128) : (eU128 x).length = 16 := by simp [eU128]
@[simp] theorem eI64_len (x : I64) : (eI64 x).length = 8 := by simp [eI64]
@[simp] theorem eBool_len (b : Bool) : (eBool b).length = 1 := rfl
@[simp] theorem eArr_len {n : Usize} (a : Std.Array U8 n) : (eArr a).length = n.val := by simp [eArr]

theorem arr_ext {α : Type} {n : Usize} (a b : Std.Array α n) (h : a.val = b.val) : a = b := by
  cases a with | mk la =>
  cases b with | mk lb =>
  simp only [Std.Array.val] at h
  exact congrArg _ (Data.ListN.ListN.toList_inj la lb h)

/-- Reading back what `to_le_bytes` wrote: `u64::from_le_bytes(x.to_le_bytes()) == x`. -/
theorem u64_le_roundtrip (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  have hl : List.map U8.bv (core.num.U64.to_le_bytes x).val = x.bv.toLEBytes := by
    simp only [core.num.U64.to_le_bytes, Std.Array.from_val, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  rw [UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [core.num.U64.from_le_bytes, BitVec.toNat_cast]
  rw [hl, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

theorem u16_le_roundtrip (x : U16) :
    core.num.U16.from_le_bytes (core.num.U16.to_le_bytes x) = x := by
  have hl : List.map U8.bv (core.num.U16.to_le_bytes x).val = x.bv.toLEBytes := by
    simp only [core.num.U16.to_le_bytes, Std.Array.from_val, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  rw [UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [core.num.U16.from_le_bytes, BitVec.toNat_cast]
  rw [hl, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

theorem u32_le_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  have hl : List.map U8.bv (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes, Std.Array.from_val, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  rw [UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [core.num.U32.from_le_bytes, BitVec.toNat_cast]
  rw [hl, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

theorem u128_le_roundtrip (x : U128) :
    core.num.U128.from_le_bytes (core.num.U128.to_le_bytes x) = x := by
  have hl : List.map U8.bv (core.num.U128.to_le_bytes x).val = x.bv.toLEBytes := by
    simp only [core.num.U128.to_le_bytes, Std.Array.from_val, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  rw [UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [core.num.U128.from_le_bytes, BitVec.toNat_cast]
  rw [hl, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

theorem i64_le_roundtrip (x : I64) :
    core.num.I64.from_le_bytes (core.num.I64.to_le_bytes x) = x := by
  have hl : List.map U8.bv (core.num.I64.to_le_bytes x).val = x.bv.toLEBytes := by
    simp only [core.num.I64.to_le_bytes, Std.Array.from_val, List.map_map]
    exact List.map_id'' (fun _ => rfl) _
  rw [IScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [core.num.I64.from_le_bytes, BitVec.toNat_cast]
  rw [hl, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

/-- Any 8-byte array holding `eU64 x` reads back as `x` (the form the live readers use). -/
theorem u64_read (a : Std.Array U8 8#usize) (x : U64) (h : a.val = eU64 x) :
    core.num.U64.from_le_bytes a = x := by
  have : a = core.num.U64.to_le_bytes x := arr_ext _ _ h
  rw [this, u64_le_roundtrip]

/-! ## Each field encoder is injective (so an encoding determines the struct) -/

theorem eU8_inj {x y : U8} (h : eU8 x = eU8 y) : x = y := by simpa [eU8] using h
theorem eBool_inj {x y : Bool} (h : eBool x = eBool y) : x = y := by
  cases x <;> cases y <;> simp_all [eBool]
theorem eArr_inj {n : Usize} {x y : Std.Array U8 n} (h : eArr x = eArr y) : x = y := arr_ext _ _ h
theorem eU16_inj {x y : U16} (h : eU16 x = eU16 y) : x = y := by
  rw [← u16_le_roundtrip x, ← u16_le_roundtrip y, arr_ext _ _ h]
theorem eU32_inj {x y : U32} (h : eU32 x = eU32 y) : x = y := by
  rw [← u32_le_roundtrip x, ← u32_le_roundtrip y, arr_ext _ _ h]
theorem eU64_inj {x y : U64} (h : eU64 x = eU64 y) : x = y := by
  rw [← u64_le_roundtrip x, ← u64_le_roundtrip y, arr_ext _ _ h]
theorem eU128_inj {x y : U128} (h : eU128 x = eU128 y) : x = y := by
  rw [← u128_le_roundtrip x, ← u128_le_roundtrip y, arr_ext _ _ h]
theorem eI64_inj {x y : I64} (h : eI64 x = eI64 y) : x = y := by
  rw [← i64_le_roundtrip x, ← i64_le_roundtrip y, arr_ext _ _ h]

/-- Splitting `a ++ b = c ++ d` when the heads have equal length. -/
theorem app_split {a b c d : Bytes} (h : a ++ b = c ++ d) (hl : a.length = c.length) :
    a = c ∧ b = d := List.append_inj h hl

/-- `layout_inj` peels an equation `e₁ x₁ ++ … = e₁ y₁ ++ …` field by field (after
    re-associating `++`, which is left-associative, to the right). `eBool_inj` is tried before
    `eU8_inj` (an `eBool` term also unifies with `eU8 (if b then 1 else 0)`). -/
macro "layout_inj" h:ident : tactic => `(tactic| (
  simp only [List.append_assoc] at $h:ident
  repeat (obtain ⟨hf, $h:ident⟩ := app_split $h (by simp)
          first
          | have := eBool_inj hf | have := eU8_inj hf | have := eU16_inj hf
          | have := eU32_inj hf | have := eU64_inj hf | have := eU128_inj hf
          | have := eI64_inj hf | have := eArr_inj hf)
  first
  | have := eBool_inj $h | have := eU8_inj $h | have := eU16_inj $h | have := eU32_inj $h
  | have := eU64_inj $h | have := eU128_inj $h | have := eI64_inj $h | have := eArr_inj $h
  | skip))

/-- `layout_len` computes the byte length of an encoding. -/
macro "layout_len" : tactic => `(tactic| (
  simp only [List.length_append, eU8_len, eU16_len, eU32_len, eU64_len, eU128_len, eI64_len,
    eBool_len, eArr_len]
  try rfl))

end FffProofs.Layout
