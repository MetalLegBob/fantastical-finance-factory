/- Target 100 (batch layout), part 3: the Tax program's raw reads of the AMM's `PoolState`.

   Tax does not deserialise `PoolState`; it reads raw bytes at fixed offsets
   (tax-program/src/helpers/faction_pool_reader.rs `read_faction_pool`, helpers/pool_reader.rs
   `read_pool_mint_a`, `read_pool_reserves`). The readers below are the MACHINE TRANSLATIONS of
   those functions (lean/FffLayoutTax, gaps L1-L8). The owner's layout is the Borsh encoding of the
   AMM's translated `PoolState` (amm/src/state/pool.rs). The theorems: on the bytes of ANY pool
   state `s` (behind an 8-byte discriminator), the readers return `s`'s own mints and reserves, and
   the account-length check (224) and the `initialized` byte (155) are the owner's.

   Opaque in these theorems (stated as hypotheses): the AMM program id, the CRIME / FRAUD / native
   mint constants (base58 strings, gap L5), and the AMM's `PoolState` discriminator (gap L1). -/
import FffProofs.LayoutBytes
import FffAmm.Types
import FffLayoutTax.Funs
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace FffProofs.Layout

/-- Borsh bytes of the fieldless enum `PoolType`: its variant index, one byte. -/
def ePoolType : fff_amm.state.pool.PoolType → Bytes
  | .MixedPool => [0#u8]
  | .PureT22Pool => [1#u8]

@[simp] theorem ePoolType_len (t : fff_amm.state.pool.PoolType) : (ePoolType t).length = 1 := by
  cases t <;> rfl

@[simp] theorem eArr32_len (a : Std.Array U8 32#usize) : (eArr a).length = 32 := by simp

/-- Owner: AMM `PoolState`. -/
def encPool (s : fff_amm.state.pool.PoolState) : Bytes :=
    ePoolType s.pool_type ++
    eArr s.mint_a ++
    eArr s.mint_b ++
    eArr s.vault_a ++
    eArr s.vault_b ++
    eU64 s.reserve_a ++
    eU64 s.reserve_b ++
    eU16 s.lp_fee_bps ++
    eBool s.initialized ++
    eBool s.locked ++
    eU8 s.bump ++
    eU8 s.vault_a_bump ++
    eU8 s.vault_b_bump ++
    eArr s.token_program_a ++
    eArr s.token_program_b

/-- The pool's data is 216 bytes; with the discriminator, 224. -/
theorem pool_len (s : fff_amm.state.pool.PoolState) : (encPool s).length = 216 := by
  unfold encPool; simp

/-- Tax's `POOL_ACCOUNT_LEN` (224) is exactly 8 + the AMM's `PoolState` encoding. -/
theorem pool_account_len_matches (s : fff_amm.state.pool.PoolState) :
    fff_layout_tax.helpers.faction_pool_reader.POOL_ACCOUNT_LEN.val = 8 + (encPool s).length := by
  rw [pool_len]; unfold fff_layout_tax.helpers.faction_pool_reader.POOL_ACCOUNT_LEN; rfl

/-! ## The offsets: each fixed byte range Tax reads holds the owner's field -/

section offsets
variable (d : Bytes) (hd : d.length = 8) (s : fff_amm.state.pool.PoolState)
include hd

theorem off_disc : List.slice 0 8 (d ++ encPool s) = d := by
  simp [List.slice, hd]
theorem off_mint_a : List.slice 9 41 (d ++ encPool s) = eArr s.mint_a := by
  simp [List.slice, encPool, List.drop_append, hd]
theorem off_mint_b : List.slice 41 73 (d ++ encPool s) = eArr s.mint_b := by
  simp [List.slice, encPool, List.drop_append, hd]
theorem off_reserve_a : List.slice 137 145 (d ++ encPool s) = eU64 s.reserve_a := by
  simp [List.slice, encPool, List.drop_append, hd]
theorem off_reserve_b : List.slice 145 153 (d ++ encPool s) = eU64 s.reserve_b := by
  simp [List.slice, encPool, List.drop_append, hd]
theorem off_initialized :
    (d ++ encPool s)[155]? = some (if s.initialized then 1#u8 else 0#u8) := by
  simp [encPool, hd, eBool]
theorem off_len : (d ++ encPool s).length = 224 := by
  simp [encPool, hd]
end offsets

/-- Rust `[u8] == [u8]` (Aeneas' library model) is list equality. -/
theorem slice_eq_u8 (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b
    (by intro x y; simp [liftFun2])
  cases hm : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b with
  | ret r => rw [hm] at h; simp at h; cases r <;> simp_all
  | vis e k => rw [hm] at h; simp at h
  | div => rw [hm] at h; simp at h

theorem from_eArr {n : Usize} (a : Std.Array U8 n) (h : (eArr a).length = n.val) :
    Std.Array.from (eArr a) h = a := arr_ext _ _ (by simp [eArr])

theorem u64_from_eU64 (x : U64) (h : (eU64 x).length = (8#usize).val) :
    core.num.U64.from_le_bytes (Std.Array.from (eU64 x) h) = x :=
  u64_read _ x (by simp)

open fff_layout_tax

/-! ## The live readers on the owner's bytes -/

/-- **`read_pool_mint_a` reads the owner's `mint_a`.** For an AMM-owned account whose data is
    any 8 bytes followed by the Borsh bytes of a `PoolState` `s`, the live reader returns
    `s.mint_a`. -/
theorem read_pool_mint_a_ok (pool : anchor_lang.AccountInfoData) (s : fff_amm.state.pool.PoolState)
    (d : Bytes) (amm : anchor_lang.Pubkey) (hd : d.length = 8)
    (hdata : pool.data.bytes.val = d ++ encPool s)
    (hid : constants.amm_program_id = ok amm) (hown : pool.owner = amm) :
    helpers.pool_reader.read_pool_mint_a pool = ok (.Ok s.mint_a) := by
  have hsl : pool.data.bytes.slice.val = d ++ encPool s := hdata
  have hlen : pool.data.bytes.slice.val.length = 224 := by rw [hsl]; exact off_len d hd s
  have hlen' : pool.data.bytes.val.length = 224 := hlen
  have hm := off_mint_a d hd s
  rw [← hsl] at hm
  unfold helpers.pool_reader.read_pool_mint_a
  simp [anchor_lang.OwnerRef.Insts.CoreOpsDerefDerefPubkey.deref, hid, hown,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.DataCell.borrow,
    alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index, hlen, hlen', hm,
    core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, anchor_lang.Pubkey.new_from_array, from_eArr]

/-- **`read_pool_reserves` reads the owner's reserves, SOL side first.** On the same bytes, the
    live reader returns `(reserve_a, reserve_b)` when `mint_a` is the native mint, else
    `(reserve_b, reserve_a)` (`nm` = the reader's `native_mint()`, an opaque base58 constant). -/
theorem read_pool_reserves_ok (pool : anchor_lang.AccountInfoData)
    (s : fff_amm.state.pool.PoolState) (d : Bytes) (amm nm : anchor_lang.Pubkey) (hd : d.length = 8)
    (hdata : pool.data.bytes.val = d ++ encPool s)
    (hid : constants.amm_program_id = ok amm) (hown : pool.owner = amm)
    (hnm : helpers.pool_reader.native_mint = ok nm) :
    helpers.pool_reader.read_pool_reserves pool =
      ok (.Ok (if s.mint_a = nm then (s.reserve_a, s.reserve_b) else (s.reserve_b, s.reserve_a))) := by
  have hsl : pool.data.bytes.slice.val = d ++ encPool s := hdata
  have hlen : pool.data.bytes.slice.val.length = 224 := by rw [hsl]; exact off_len d hd s
  have hlen' : pool.data.bytes.val.length = 224 := hlen
  have hm := off_mint_a d hd s
  have hra := off_reserve_a d hd s
  have hrb := off_reserve_b d hd s
  rw [← hsl] at hm hra hrb
  unfold helpers.pool_reader.read_pool_reserves
  simp [anchor_lang.OwnerRef.Insts.CoreOpsDerefDerefPubkey.deref, hid, hown, hnm,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.DataCell.borrow,
    alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index, hlen, hlen', hm, hra, hrb,
    anchor_lang.Pubkey.Insts.CoreConvertTryFromSharedASliceU8Tuple.try_from,
    core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, from_eArr, u64_from_eU64, lift]
  split <;> simp_all

/-- **`read_faction_pool` reads the owner's pool.** For an AMM-owned account of exactly 224 bytes
    whose first 8 bytes are the AMM's `PoolState` discriminator and the rest are the Borsh bytes of
    an INITIALIZED `PoolState` `s`, the live reader classifies `s.mint_a` / `s.mint_b` (its own
    helper `classify_faction_pool`) and returns `s`'s reserves, oriented faction-first, and the
    other mint as the quote mint. -/
theorem read_faction_pool_ok (pool : anchor_lang.AccountInfoData)
    (s : fff_amm.state.pool.PoolState) (disc : Slice U8) (ammId crime fraud : anchor_lang.Pubkey)
    (fa ic : Bool) (hd : disc.val.length = 8)
    (hdata : pool.data.bytes.val = disc.val ++ encPool s)
    (hid : constants.amm_program_id = ok ammId) (hown : pool.owner = ammId)
    (hdisc : fff_layout_tax.amm.state.PoolState.Insts.Anchor_langDiscriminator.DISCRIMINATOR = ok disc)
    (hinit : s.initialized = true)
    (hc : constants.crime_mint = ok crime) (hf : constants.fraud_mint = ok fraud)
    (hcls : helpers.faction_pool_reader.classify_faction_pool s.mint_a s.mint_b crime fraud
      = ok (.Ok (fa, ic))) :
    helpers.faction_pool_reader.read_faction_pool pool = ok (.Ok
      { faction_is_a := fa, is_crime := ic,
        quote_mint := if fa then s.mint_b else s.mint_a,
        faction_reserve := if fa then s.reserve_a else s.reserve_b,
        quote_reserve := if fa then s.reserve_b else s.reserve_a }) := by
  have hsl : pool.data.bytes.slice.val = disc.val ++ encPool s := hdata
  have hlen : pool.data.bytes.slice.val.length = 224 := by rw [hsl]; exact off_len _ hd s
  have hlen' : pool.data.bytes.val.length = 224 := hlen
  have h0 := off_disc _ hd s
  have hma := off_mint_a _ hd s
  have hmb := off_mint_b _ hd s
  have hra := off_reserve_a _ hd s
  have hrb := off_reserve_b _ hd s
  have hi := off_initialized _ hd s
  rw [← hsl] at h0 hma hmb hra hrb hi
  have h0' : List.take 8 pool.data.bytes.slice.val = disc.val := by simpa [List.slice] using h0
  have hdv : ∀ h, Slice.from (List.take 8 pool.data.bytes.slice.val) h = disc := by
    intro h; rw [Slice.eq_iff, Slice.from_val, h0']
  have h224 : Usize.ofNatCore 224 (by rcases System.Platform.numBits_eq with h | h <;> simp [h])
      = 224#usize := rfl
  have h155 : ∀ h, pool.data.bytes.slice.val[155]'h = 1#u8 := by
    intro h; rw [List.getElem?_eq_getElem h, hinit] at hi; simpa using hi
  unfold helpers.faction_pool_reader.read_faction_pool
  simp [anchor_lang.OwnerRef.Insts.CoreOpsDerefDerefPubkey.deref, hid, hown, hdisc, hc, hf, h155,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.DataCell.borrow,
    alloc.vec.Vec.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Slice.index_usize, hlen, hlen', h224,
    hma, hmb, hra, hrb, slice_eq_u8, hdv,
    anchor_lang.Pubkey.Insts.CoreConvertTryFromSharedASliceU8Tuple.try_from,
    core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, from_eArr, u64_from_eU64, lift, hcls,
    helpers.faction_pool_reader.oriented_reserves, helpers.faction_pool_reader.POOL_ACCOUNT_LEN]
  cases fa <;> simp

/-- The `initialized` byte Tax checks (offset 155) is the owner's `initialized` flag: on the bytes
    of an UNINITIALIZED pool the live reader refuses (returns an error). -/
theorem read_faction_pool_uninit (pool : anchor_lang.AccountInfoData)
    (s : fff_amm.state.pool.PoolState) (disc : Slice U8) (ammId : anchor_lang.Pubkey)
    (hd : disc.val.length = 8)
    (hdata : pool.data.bytes.val = disc.val ++ encPool s)
    (hid : constants.amm_program_id = ok ammId) (hown : pool.owner = ammId)
    (hdisc : fff_layout_tax.amm.state.PoolState.Insts.Anchor_langDiscriminator.DISCRIMINATOR = ok disc)
    (hinit : s.initialized = false) :
    ∃ e, helpers.faction_pool_reader.read_faction_pool pool = ok (.Err e) := by
  have hsl : pool.data.bytes.slice.val = disc.val ++ encPool s := hdata
  have hlen : pool.data.bytes.slice.val.length = 224 := by rw [hsl]; exact off_len _ hd s
  have hlen' : pool.data.bytes.val.length = 224 := hlen
  have h0 := off_disc _ hd s
  have hi := off_initialized _ hd s
  rw [← hsl] at h0 hi
  have h0' : List.take 8 pool.data.bytes.slice.val = disc.val := by simpa [List.slice] using h0
  have hdv : ∀ h, Slice.from (List.take 8 pool.data.bytes.slice.val) h = disc := by
    intro h; rw [Slice.eq_iff, Slice.from_val, h0']
  have h224 : Usize.ofNatCore 224 (by rcases System.Platform.numBits_eq with h | h <;> simp [h])
      = 224#usize := rfl
  have h155 : ∀ h, pool.data.bytes.slice.val[155]'h = 0#u8 := by
    intro h; rw [List.getElem?_eq_getElem h, hinit] at hi; simpa using hi
  unfold helpers.faction_pool_reader.read_faction_pool
  simp [anchor_lang.OwnerRef.Insts.CoreOpsDerefDerefPubkey.deref, hid, hown, hdisc, h155,
    anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq, anchor_lang.DataCell.borrow,
    alloc.vec.Vec.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Slice.index_usize, hlen, hlen', h224, slice_eq_u8, hdv,
    anchor_lang.error.Error.Insts.CoreConvertFromTaxError.from,
    helpers.faction_pool_reader.POOL_ACCOUNT_LEN]

end FffProofs.Layout
