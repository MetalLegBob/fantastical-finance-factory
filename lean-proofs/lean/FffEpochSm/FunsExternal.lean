/- Hand-written fills for the items Aeneas leaves opaque in the epoch state-machine model
   (crate `rust/fff_epoch_sm`). Each is listed in docs/batch-epoch.md (gaps E1-E33). A `def` is a
   TRUST ASSUMPTION that it matches the Rust it stands for (Rust `core`, or the stand-in's Rust
   body); an `opaque` adds no assumption: proofs cannot see its value, so every theorem holds for
   ANY result it returns. -/
module
public import Aeneas
public import FffEpochSm.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.setOption false
set_option linter.style.longLine false
open fff_epoch_sm
namespace fff_epoch_sm

/-! ## Rust `core` -/

/-- Gap E1. `RangeInclusive::contains` (library/core/src/ops/range.rs, via
    `RangeBounds::contains`): `start <= item && (if exhausted { item < end } else { item <= end })`,
    short-circuiting. Same as AMM gap A2. -/
@[rust_fun
  "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains
  {Idx : Type _} {U : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx)
  (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U) (cmpPartialOrdInst2 :
  core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U) :
  Result Bool := do
  let lo ← cmpPartialOrdInst1.le r.start item
  if lo then
    if r.exhausted then cmpPartialOrdInst2.lt item r.«end»
    else cmpPartialOrdInst2.le item r.«end»
  else ok false

/-- Gap E2. `Option::and_then` (library/core/src/option.rs): `None` stays `None`; `Some x` calls
    the closure on `x`. -/
@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTOptionInst :
  core.ops.function.FnOnce F T (Option U)) (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x

/-- Gap E3. `Option::zip` (library/core/src/option.rs): `Some (a, b)` when both are `Some`. -/
@[rust_fun "core::option::{core::option::Option<@T>}::zip"]
def core.option.Option.zip {T : Type _} {U : Type _} (a : Option T) (b : Option U) :
    Result (Option (T × U)) :=
  match a, b with
  | some x, some y => ok (some (x, y))
  | _, _ => ok none

/-! ## Keys -/

/-- Gap E4. `Pubkey == Pubkey` (derived `PartialEq` on 32 bytes): byte-wise equality. -/
@[rust_fun
  "anchor_lang::{core::cmp::PartialEq<anchor_lang::Pubkey, anchor_lang::Pubkey>}::eq"]
def anchor_lang.Pubkey.Insts.CoreCmpPartialEqPubkey.eq
  (a b : anchor_lang.Pubkey) : Result Bool :=
  Aeneas.Std.Result.ok (decide (a = b))

/-- The all-zero key, `Pubkey::default()`. -/
def zeroKey : anchor_lang.Pubkey :=
  Array.make 32#usize (List.replicate 32 0#u8) (by simp)

/-- Gap E5. `Pubkey::default()` (derived `Default` on `[u8; 32]`): the all-zero key. -/
@[rust_fun "anchor_lang::{core::default::Default<anchor_lang::Pubkey>}::default"]
def anchor_lang.Pubkey.Insts.CoreDefaultDefault.default : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok zeroKey

def b58Alphabet : List Nat :=
  "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList.map Char.toNat

/-- Gap E6. `__pubkey_from_str` (the stand-in's `pubkey!`): base58-decode into 32 big-endian
    bytes; panic on a non-base58 byte or more than 32 bytes. Same as AMM gap A9. -/
@[rust_fun "anchor_lang::__pubkey_from_str"]
def anchor_lang.__pubkey_from_str (s : Str) : Result anchor_lang.Pubkey :=
  match s.val.foldlM (fun n (c : Std.U8) => (b58Alphabet.idxOf? c.val).map (n * 58 + ·)) 0 with
  | none => Aeneas.Std.Result.fail .panic
  | some n =>
    if n < 2 ^ 256 then
      Aeneas.Std.Result.ok (Array.make 32#usize
        ((List.range 32).map (fun i => (⟨BitVec.ofNat _ ((n / 256 ^ (31 - i)) % 256)⟩ : Std.U8)))
        (by simp))
    else Aeneas.Std.Result.fail .panic

/-! ## Sysvars and account plumbing -/

/-- Gap E7. `Clock::get()` — `opaque`: every theorem holds for any result (any slot). -/
@[rust_fun "anchor_lang::{anchor_lang::Clock}::get"]
opaque anchor_lang.Clock.get : Result (core.result.Result anchor_lang.Clock anchor_lang.error.Error) :=
  Aeneas.Std.Result.ok (core.result.Result.Ok ⟨0#u64, 0#i64⟩)

/-- Gap E8. `Signer::key` (stand-in): the signer's key. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::key"]
def anchor_lang.SignerData.key (s : anchor_lang.SignerData) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok s.info.key

/-- Gap E9. `Signer::to_account_info` (stand-in): the signer's `AccountInfo`. -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::to_account_info"]
def anchor_lang.SignerData.to_account_info (s : anchor_lang.SignerData) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok s.info

/-- Gap E10. `Signer::lamports` / `SystemAccount::lamports` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::SignerData}::lamports"]
def anchor_lang.SignerData.lamports (s : anchor_lang.SignerData) : Result Std.U64 :=
  Aeneas.Std.Result.ok s.info.lamports

/-- Gap E11. `AccountInfo::key` (stand-in). -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::key"]
def anchor_lang.AccountInfoData.impl.key (a : anchor_lang.AccountInfoData) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.key

/-- Gap E12. `AccountInfo::try_borrow_data` — `opaque`: any account data. -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::try_borrow_data"]
opaque anchor_lang.AccountInfoData.try_borrow_data :
    anchor_lang.AccountInfoData → Result anchor_lang.DataBorrow :=
  fun _ => Aeneas.Std.Result.ok ⟨alloc.vec.Vec.new Std.U8⟩

/-- Gap E13. `AccountInfo::to_account_info` (stand-in): a clone, i.e. the same value. -/
@[rust_fun "anchor_lang::{anchor_lang::AccountInfoData}::to_account_info"]
def anchor_lang.AccountInfoData.to_account_info (a : anchor_lang.AccountInfoData) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a

/-- Gap E14. `<DataBorrow as Try>::branch` (stand-in): always `Continue` with the data. -/
@[rust_fun
  "anchor_lang::{core::ops::try_trait::Try<anchor_lang::DataBorrow>}::branch"]
def anchor_lang.DataBorrow.Insts.CoreOpsTry_traitTry.branch (d : anchor_lang.DataBorrow) :
    Result (core.ops.control_flow.ControlFlow
      (core.result.Result Never anchor_lang.error.Error) (alloc.vec.Vec Std.U8)) :=
  Aeneas.Std.Result.ok (core.ops.control_flow.ControlFlow.Continue d.r)

/-- Gap E15. `Program::to_account_info` (stand-in): the program account's `AccountInfo`. -/
@[rust_fun "anchor_lang::{anchor_lang::Program<'info, @T>}::to_account_info"]
def anchor_lang.Program.to_account_info {T : Type _} (p : anchor_lang.Program T) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok p.info

/-- Gap E16. `Account::key` (stand-in): the account's key. -/
@[rust_fun "anchor_lang::{anchor_lang::Account<'info, @T>}::key"]
def anchor_lang.Account.key {T : Type _} (a : anchor_lang.Account T) : Result anchor_lang.Pubkey :=
  Aeneas.Std.Result.ok a.info.key

/-- Gap E17. `CpiContext::new` — `opaque` (only handed to the opaque ORAO CPI). -/
@[rust_fun "anchor_lang::{anchor_lang::CpiContext<'a, 'b, 'c, 'info, @T>}::new"]
opaque anchor_lang.CpiContext.new {T : Type _} :
    anchor_lang.AccountInfoData → T → Result (anchor_lang.CpiContext T) :=
  fun _ _ => Aeneas.Std.Result.fail .panic

/-- Gap E18. `invoke_signed` — `opaque` (the trigger bounty's System transfer; any outcome). -/
@[rust_fun "anchor_lang::solana_program::program::invoke_signed"]
opaque anchor_lang.solana_program.program.invoke_signed :
    anchor_lang.solana_program.instruction.Instruction → Slice anchor_lang.AccountInfoData →
    Slice (Slice (Slice Std.U8)) → Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

/-- Gap E19. `system_instruction::transfer` — `opaque` (builds the instruction only). -/
@[rust_fun "anchor_lang::solana_program::system_instruction::transfer"]
opaque anchor_lang.solana_program.system_instruction.transfer :
    anchor_lang.KeyRef → anchor_lang.KeyRef → Std.U64 →
    Result anchor_lang.solana_program.instruction.Instruction :=
  fun _ _ _ => Aeneas.Std.Result.fail .panic

/-- Gap E20. `Rent::minimum_balance` — `opaque` (any rent-exempt minimum). -/
@[rust_fun "anchor_lang::solana_program::rent::{anchor_lang::solana_program::rent::Rent}::minimum_balance"]
opaque anchor_lang.solana_program.rent.Rent.minimum_balance :
    anchor_lang.solana_program.rent.Rent → Std.Usize → Result Std.U64 :=
  fun _ _ => Aeneas.Std.Result.ok 0#u64

/-- Gap E21. `Rent::get()` — `opaque`. -/
@[rust_fun
  "anchor_lang::solana_program::rent::{anchor_lang::solana_program::sysvar::Sysvar<anchor_lang::solana_program::rent::Rent>}::get"]
opaque anchor_lang.solana_program.rent.Rent.Insts.Anchor_langSolana_programSysvarSysvar.get :
    Result (core.result.Result anchor_lang.solana_program.rent.Rent anchor_lang.error.Error) :=
  Aeneas.Std.Result.ok (core.result.Result.Ok ⟨0#u64⟩)

/-- Gap E22. `Account::to_account_info` (stand-in): the account's `AccountInfo`. -/
@[rust_fun "anchor_lang::{anchor_lang::Account<'info, @T>}::to_account_info"]
def anchor_lang.Account.to_account_info {T : Type _} (a : anchor_lang.Account T) :
    Result anchor_lang.AccountInfoData :=
  Aeneas.Std.Result.ok a.info

/-- Gap E23. `<Account<T> as Deref>::deref` (stand-in): the account data. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::Deref<anchor_lang::Account<'info, @T>, @T>}::deref"]
def anchor_lang.Account.Insts.CoreOpsDerefDeref.deref
  {T : Type _} (a : anchor_lang.Account T) : Result T :=
  Aeneas.Std.Result.ok a.data

/-- Gap E24. `<Account<T> as DerefMut>::deref_mut` (stand-in): the data and its write-back. -/
@[rust_fun
  "anchor_lang::{core::ops::deref::DerefMut<anchor_lang::Account<'info, @T>, @T>}::deref_mut"]
def anchor_lang.Account.Insts.CoreOpsDerefDerefMut.deref_mut
  {T : Type _} (a : anchor_lang.Account T) : Result (T × (T → anchor_lang.Account T)) :=
  Aeneas.Std.Result.ok (a.data, fun d => { a with data := d })

/-! ## ORAO VRF (stand-in, see `rust/stand-ins/orao_solana_vrf`) -/

/-- Gap E25. `RandomnessAccountVersion == RandomnessAccountVersion` (derived). -/
@[rust_fun
  "orao_solana_vrf::epoch_sm::state::{core::cmp::PartialEq<orao_solana_vrf::epoch_sm::state::RandomnessAccountVersion, orao_solana_vrf::epoch_sm::state::RandomnessAccountVersion>}::eq"]
def orao_solana_vrf.epoch_sm.state.RandomnessAccountVersion.Insts.CoreCmpPartialEqRandomnessAccountVersion.eq
  (a b : orao_solana_vrf.epoch_sm.state.RandomnessAccountVersion) : Result Bool :=
  match a, b with
  | .V1, .V1 => ok true
  | .V2, .V2 => ok true
  | _, _ => ok false

/-- Gap E26. `RandomnessAccountData::try_deserialize` — `opaque`: any parsed request account (or
    an error), whatever the account bytes are. -/
@[rust_fun
  "orao_solana_vrf::epoch_sm::state::{orao_solana_vrf::epoch_sm::state::RandomnessAccountData}::try_deserialize"]
opaque orao_solana_vrf.epoch_sm.state.RandomnessAccountData.try_deserialize :
    Slice Std.U8 → Result ((core.result.Result orao_solana_vrf.epoch_sm.state.RandomnessAccountData
      anchor_lang.error.Error) × (Slice Std.U8)) :=
  fun s => Aeneas.Std.Result.ok (core.result.Result.Err (), s)

/-- Gap E27. `RandomnessAccountData::version` (stand-in body: the stored version). Since the
    parse (E26) is opaque, any version can arise; this adds no restriction. -/
@[rust_fun
  "orao_solana_vrf::epoch_sm::state::{orao_solana_vrf::epoch_sm::state::RandomnessAccountData}::version"]
def orao_solana_vrf.epoch_sm.state.RandomnessAccountData.impl.version
    (d : orao_solana_vrf.epoch_sm.state.RandomnessAccountData) :
    Result orao_solana_vrf.epoch_sm.state.RandomnessAccountVersion :=
  ok d.version

/-- Gap E28. `RandomnessAccountData::seed` (stand-in body: the stored request seed). -/
@[rust_fun
  "orao_solana_vrf::epoch_sm::state::{orao_solana_vrf::epoch_sm::state::RandomnessAccountData}::seed"]
def orao_solana_vrf.epoch_sm.state.RandomnessAccountData.impl.seed
    (d : orao_solana_vrf.epoch_sm.state.RandomnessAccountData) : Result (Array Std.U8 32#usize) :=
  ok d.seed

/-- Gap E29. `RandomnessAccountData::fulfilled_randomness` (stand-in body: the revealed 64
    bytes, `None` until the oracle has fulfilled the request). -/
@[rust_fun
  "orao_solana_vrf::epoch_sm::state::{orao_solana_vrf::epoch_sm::state::RandomnessAccountData}::fulfilled_randomness"]
def orao_solana_vrf.epoch_sm.state.RandomnessAccountData.fulfilled_randomness
    (d : orao_solana_vrf.epoch_sm.state.RandomnessAccountData) :
    Result (Option (Array Std.U8 64#usize)) :=
  ok d.randomness

/-- Gap E30. `randomness_account_address(program, seed)` — `opaque` (the request PDA for a
    seed). Properties of PDA derivation are stated as hypotheses where used. -/
@[rust_fun "orao_solana_vrf::epoch_sm::randomness_account_address"]
opaque orao_solana_vrf.epoch_sm.randomness_account_address :
    anchor_lang.Pubkey → Array Std.U8 32#usize → Result anchor_lang.Pubkey :=
  fun k _ => Aeneas.Std.Result.ok k

/-- Gap E31. ORAO `request_v2` CPI — `opaque` (may fail; changes nothing the model tracks). -/
@[rust_fun "orao_solana_vrf::epoch_sm::cpi::request_v2"]
opaque orao_solana_vrf.epoch_sm.cpi.request_v2 :
    anchor_lang.CpiContext orao_solana_vrf.epoch_sm.cpi.accounts.RequestV2 →
    Array Std.U8 32#usize → Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

/-! ## Live helpers kept opaque (`--opaque` in scripts/extract.sh) -/

/-- Gap E32. `helpers::staking::finalize_staking_epoch` (the CPI into Staking's
    `update_cumulative`) — `opaque`: any outcome. Its effect on Staking is modelled on the
    Staking side (target 64, `EpochStaking.lean`). -/
opaque helpers.staking.finalize_staking_epoch :
    anchor_lang.AccountInfoData → anchor_lang.AccountInfoData → anchor_lang.AccountInfoData →
    Std.U8 → Std.U32 → Result (core.result.Result Unit anchor_lang.error.Error) :=
  fun _ _ _ _ _ => Aeneas.Std.Result.ok (core.result.Result.Ok ())

/-- Gap E33. `helpers::vrf::epoch_vrf_seed` (sha256 of a domain tag, the epoch-state key, the
    genesis slot, the epoch and the attempt) — `opaque`. Where a theorem needs sha256 to be
    collision-free it says so as a hypothesis (`SeedInjective`). -/
opaque helpers.vrf.epoch_vrf_seed :
    anchor_lang.Pubkey → Std.U64 → Std.U32 → Std.U8 → Result (Array Std.U8 32#usize) :=
  fun k _ _ _ => Aeneas.Std.Result.ok k
