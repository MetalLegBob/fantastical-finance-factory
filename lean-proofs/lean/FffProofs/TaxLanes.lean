/- Tax batch, lane half: HAND TRANSCRIPTIONS of the five taxed swap lanes and of the split, with
   the arithmetic done by the machine-translated live helpers (`calculate_tax` from FffTax,
   `split_distribution` from FffPure; both pinned copies of tax_math.rs).

   Why hand copies: the swap handlers do not translate (Aeneas loop-join limit on the
   `remaining_accounts` loops, then an internal error; docs/batch-tax.md blocker B1), and
   split.rs hits the aeneas#1570 pattern (blocker B2). So, as in the Carnage batch, each lane's
   gates and value path are copied below as a labelled Lean definition, citing the pinned lines
   (rust/fff_tax/src/instructions/*.rs and helpers/split.rs = live at 09fa2c6fc), and the copy is
   mutation-tested (docs/mutations-2026-12-14.md, Tax batch).

   What a lane copy keeps: every `require!` in order, every value-moving CPI with its source,
   destination and amount, and every checked arithmetic step. What it drops: account metas,
   signer seeds, events, and the byte layout of instruction data (the amounts are kept).

   Named assumptions (TS-*), used only through the semantics `step` below:
     TS-SYS   a System transfer of n moves n lamports from source to destination;
     TS-TOK   an SPL Token Transfer / transfer_checked of n moves n token units (and, between two
              native-WSOL accounts, n lamports too); the mint policy (checked by every lane via
              the opaque AMM `validate_amount_preserving_mint`) means no transfer fee;
     TS-CLOSE CloseAccount moves all the account's lamports to the destination and leaves it empty;
     TS-NEW   create_account moves n lamports from the funder to the new account;
              InitializeAccount3 leaves the token amount at 0;
     TS-AMM   the AMM CPI runs `swap_sol_pool` (proven at handler level in AmmHandlers.lean):
              on success it takes exactly `amount_in` from the input account (`swap_ok_inv_*`,
              input leg) and credits `out` ≥ its minimum to the output account, with
              `out > 0` (swap_sol_pool.rs:137-151, the two nonzero checks);
     TS-ATOM  a failing CPI aborts the whole transaction, so on success every listed CPI ran. -/
import FffProofs.TaxLive
import FffProofs.TaxSplit
import FffProofs.CarnagePause
open Aeneas Aeneas.Std Result

namespace FffProofs.TaxLanes
open FffProofs.TaxLive
noncomputable section

/-! ## Errors, reads, accounts, CPIs -/

inductive Err where
  | pre | TradingPauseActive | EpochPauseActive | pool | TaxOverflow | InsufficientInput
  | InsufficientOutput | SlippageExceeded | InvalidTreasury | amm
  deriving DecidableEq, Repr

/-- Everything a lane reads before it moves value. -/
structure Reads where
  /-- every check before the pause gates: the two mint-policy checks, the EpochState owner,
      discriminator and `initialized` (e.g. swap_sol_buy.rs:56-87) -/
  preOk : Bool
  /-- `epoch_state.trading_paused` -/
  paused : Bool
  /-- `epoch_state.pause_end_slot` -/
  pauseEnd : Nat
  /-- `Clock::get()` (none: the sysvar read failed) -/
  clock : Option Nat
  /-- every pool-identity / account check after the pause gates (e.g. swap_sol_buy.rs:101-127;
      swap_sol_sell.rs:121-165 also has the SPL-program and destination≠intermediary checks) -/
  poolOk : Bool
  /-- `get_tax_bps(pool-derived token, direction)` -/
  bps : U16
  /-- split.rs:37-41: the treasury account is the hard-coded treasury -/
  treasuryOk : Bool

/-- The gate block, in live order. swap_sol_buy.rs:56-129, swap_sol_buy_wsol.rs:54-126,
    swap_sol_sell.rs:77-165, swap_spl_buy.rs:47-87, swap_spl_sell.rs:40-97: pre-checks, then
    `require!(!trading_paused)`, then `require!(Clock::get()?.slot >= pause_end_slot)`, then the
    pool checks. -/
def gates (r : Reads) : Except Err Unit :=
  if !r.preOk then .error .pre
  else if r.paused then .error .TradingPauseActive
  else match r.clock with
    | none => .error .pre
    | some s => if s < r.pauseEnd then .error .EpochPauseActive
                else if !r.poolOk then .error .pool else .ok ()

inductive Acct where
  | user | userWsol | userQuote | userFaction | intermediary | swapAuthority
  | escrow | carnageVault | treasury | sweepAta
  deriving DecidableEq, Repr

/-- Native-WSOL token accounts: a token transfer between two of them also moves lamports. -/
def native : Acct → Bool
  | .userWsol | .intermediary => true
  | _ => false

inductive Cpi where
  /-- System transfer (TS-SYS) -/
  | sys (src dst : Acct) (n : Nat)
  /-- Staking `deposit_rewards(n)`: moves nothing, raises `pending_rewards` -/
  | deposit (n : Nat)
  /-- AMM `swap_sol_pool(amount_in, dir, minimum)`: input account → pool, pool → output (TS-AMM) -/
  | amm (src dst : Acct) (n : Nat) (minOut : Nat)
  /-- SPL Transfer / transfer_checked (TS-TOK) -/
  | tok (src dst : Acct) (n : Nat)
  /-- CloseAccount (TS-CLOSE) -/
  | close (acct dst : Acct)
  /-- create_account (TS-NEW) -/
  | create (funder acct : Acct) (n : Nat)
  /-- InitializeAccount3 (TS-NEW) -/
  | init (acct : Acct)
  deriving DecidableEq, Repr

/-! ## Live arithmetic -/

/-- Live `calculate_tax` (FffTax), as the Option the handler `.ok_or`s. -/
noncomputable def liveTax (a : U64) (bps : U16) : Option U64 :=
  open Classical in
  if h : ∃ o, fff_tax.helpers.tax_math.calculate_tax a bps = ok o then Classical.choose h else none

/-- Live `split_distribution` (FffPure; pinned tax_math.rs). -/
noncomputable def liveSplit (t : U64) : Option (U64 × U64 × U64) :=
  open Classical in
  if h : ∃ o, fff_pure.tax_math.split_distribution t = ok o then Classical.choose h else none

theorem liveTax_of (a : U64) (bps : U16) (o : Option U64)
    (h : fff_tax.helpers.tax_math.calculate_tax a bps = ok o) : liveTax a bps = o := by
  have hx : ∃ o, fff_tax.helpers.tax_math.calculate_tax a bps = ok o := ⟨o, h⟩
  unfold liveTax; rw [dif_pos hx]
  have := Classical.choose_spec hx
  exact Result.ok_injective (this.symm.trans h)

theorem liveSplit_of (t : U64) (o : Option (U64 × U64 × U64))
    (h : fff_pure.tax_math.split_distribution t = ok o) : liveSplit t = o := by
  have hx : ∃ o, fff_pure.tax_math.split_distribution t = ok o := ⟨o, h⟩
  unfold liveSplit; rw [dif_pos hx]
  have := Classical.choose_spec hx
  exact Result.ok_injective (this.symm.trans h)

theorem liveTax_eq (a : U64) (bps : U16) (hb : bps.val ≤ 10000) :
    ∃ t : U64, liveTax a bps = some t ∧ t.val = a.val * bps.val / 10000 := by
  obtain ⟨t, h, hv⟩ := FffProofs.calculate_tax_spec a bps hb
  exact ⟨t, liveTax_of a bps _ (by rw [calculate_tax_same]; exact h), hv⟩

theorem liveTax_le (a : U64) (bps : U16) (t : U64) (h : liveTax a bps = some t) :
    t.val * 10000 ≤ a.val * bps.val ∧ (bps.val ≤ 10000) := by
  by_cases hb : bps.val ≤ 10000
  · obtain ⟨t', h', hv⟩ := liveTax_eq a bps hb
    rw [h'] at h; cases h
    exact ⟨by rw [hv]; exact Nat.div_mul_le_self _ _, hb⟩
  · have := FffProofs.calculate_tax_none a bps (by omega)
    rw [liveTax_of a bps none (by rw [calculate_tax_same]; exact this)] at h; cases h

theorem liveSplit_eq (t : U64) :
    ∃ s c v : U64, liveSplit t = some (s, c, v) ∧ s.val + c.val + v.val = t.val := by
  obtain ⟨s, c, v, h, hs⟩ := FffProofs.split_distribution_sums t
  exact ⟨s, c, v, liveSplit_of t _ h, hs⟩

/-! ## The split (helpers/split.rs:33-123), hand copy -/

/-- split.rs:37-41 treasury check; :43-44 `split_distribution(tax)?`; :55-98 staking leg
    (System transfer source → escrow, then the `deposit_rewards(staking)` CPI); :100-110 Carnage
    leg; :112-122 treasury leg. Each leg only when its portion is > 0. -/
def split (r : Reads) (src : Acct) (tax : U64) : Except Err (List Cpi) :=
  if !r.treasuryOk then .error .InvalidTreasury else
  match liveSplit tax with
  | none => .error .TaxOverflow
  | some (s, c, v) => .ok (
      (if 0 < s.val then [.sys src .escrow s.val, .deposit s.val] else []) ++
      (if 0 < c.val then [.sys src .carnageVault c.val] else []) ++
      (if 0 < v.val then [.sys src .treasury v.val] else []))

/-! ## The five lanes, hand copies -/

/-- swap_sol_buy.rs:47-300. Gates; tax on the input (:136); `sol_to_swap = amount_in - tax`
    checked (:141-143); `require!(sol_to_swap > 0)` (:146); split from the user's native SOL
    (:154-168); AMM AtoB with `sol_to_swap` from the user's WSOL account (:260). -/
def solBuy (r : Reads) (amountIn minOut : U64) : Except Err (List Cpi) :=
  match gates r with
  | .error e => .error e
  | .ok () =>
  match liveTax amountIn r.bps with
  | none => .error .TaxOverflow
  | some tax =>
  if amountIn.val < tax.val then .error .TaxOverflow else
  if amountIn.val - tax.val = 0 then .error .InsufficientInput else
  match split r .user tax with
  | .error e => .error e
  | .ok sp => .ok (sp ++ [.amm .userWsol .userFaction (amountIn.val - tax.val) minOut.val])

/-- swap_sol_buy_wsol.rs:49-330. Gates; tax (:131); checked sub (:132-134); `> 0` (:135); tax
    WSOL user → intermediary (:162); close intermediary → swap_authority (:183); split from
    swap_authority (:196); re-create (:225) and re-init (:248) the intermediary; AMM AtoB with
    `sol_to_swap` from the user's WSOL account (:320). -/
def solBuyWsol (r : Reads) (amountIn minOut : U64) (rentNew : Nat) : Except Err (List Cpi) :=
  match gates r with
  | .error e => .error e
  | .ok () =>
  match liveTax amountIn r.bps with
  | none => .error .TaxOverflow
  | some tax =>
  if amountIn.val < tax.val then .error .TaxOverflow else
  if amountIn.val - tax.val = 0 then .error .InsufficientInput else
  match split r .swapAuthority tax with
  | .error e => .error e
  | .ok sp => .ok ([.tok .userWsol .intermediary tax.val, .close .intermediary .swapAuthority] ++
      sp ++ [.create .swapAuthority .intermediary rentNew, .init .intermediary,
             .amm .userWsol .userFaction (amountIn.val - tax.val) minOut.val])

/-- swap_spl_buy.rs:37-200. `require!(amount_in > 0)` (:42); gates; tax (:88); checked sub
    (:89-91); `> 0` (:92); tax from the user's quote account to the sweep ATA (:101-113); AMM with
    `swap_input` from the user's quote account (:186); `amount_out = after - before` (:189-192)
    and `require!(amount_out >= minimum_output)` (:193). `out` is the AMM's credit (TS-AMM). -/
def splBuy (r : Reads) (amountIn minOut : U64) (out : Nat) : Except Err (List Cpi) :=
  if amountIn.val = 0 then .error .InsufficientInput else
  match gates r with
  | .error e => .error e
  | .ok () =>
  match liveTax amountIn r.bps with
  | none => .error .TaxOverflow
  | some tax =>
  if amountIn.val < tax.val then .error .TaxOverflow else
  if amountIn.val - tax.val = 0 then .error .InsufficientInput else
  if out < minOut.val then .error .SlippageExceeded else
  .ok [.tok .userQuote .sweepAta tax.val,
       .amm .userQuote .userFaction (amountIn.val - tax.val) minOut.val]

/-- The sell gross floor, swap_sol_sell.rs:204-223 = swap_spl_sell.rs:101-117:
    `ceil(min × 10000 / (10000 − bps))` when `min > 0 && bps < 10000`, else 0; u128 maths, then
    `u64::try_from` (the only step that can fail). -/
def grossFloor (m bps : Nat) : Option Nat :=
  if 0 < m ∧ bps < 10000 then
    let q := (m * 10000 + (10000 - bps - 1)) / (10000 - bps)
    if q ≤ U64.max then some q else none
  else some 0

/-- swap_sol_sell.rs:71-460. Gates (incl. the SPL-program and destination checks, :154-165);
    gross floor (:204-223); AMM BtoA, faction in, gross WSOL out to the INTERMEDIARY (:290);
    `gross = after - before` (:295-299; = the AMM's credit `out`, `sell_gross_is_diff`); tax on
    gross (:304); `net = gross - tax` checked (:312-314); `require!(net > 0)` (:317);
    `require!(net >= minimum_output)` (:319); forward `net` intermediary → user WSOL (:351);
    close intermediary → swap_authority (:374); split from swap_authority (:387); re-create
    (:420, `rent.minimum_balance(165)` = `rentNew`) and re-init (:446) the intermediary.
    The AMM refuses an output below its minimum or of 0 (TS-AMM): `.amm` error. -/
def solSell (r : Reads) (amountIn minOut out : U64) (rentNew : Nat) : Except Err (List Cpi) :=
  match gates r with
  | .error e => .error e
  | .ok () =>
  match grossFloor minOut.val r.bps.val with
  | none => .error .TaxOverflow
  | some fl =>
  if out.val < fl ∨ out.val = 0 then .error .amm else
  match liveTax out r.bps with
  | none => .error .TaxOverflow
  | some tax =>
  if out.val < tax.val then .error .TaxOverflow else
  if out.val - tax.val = 0 then .error .InsufficientOutput else
  if out.val - tax.val < minOut.val then .error .SlippageExceeded else
  match split r .swapAuthority tax with
  | .error e => .error e
  | .ok sp => .ok ([.amm .userFaction .intermediary amountIn.val fl,
      .tok .intermediary .userWsol (out.val - tax.val), .close .intermediary .swapAuthority] ++
      sp ++ [.create .swapAuthority .intermediary rentNew, .init .intermediary])

/-- swap_spl_sell.rs:30-235. `require!(amount_in > 0)` (:35); gates (incl. sweep-ATA checks
    :87-95); gross floor (:101-117); `sweep_before` (:121); AMM, faction in, gross quote out to
    the SWEEP ATA (:187); reload, `gross = after - before` (:191-197); tax (:198); net checked
    (:199-201); `net > 0` (:202); `net >= min` (:203); forward `net` sweep ATA → user quote,
    signed by the sweep authority (:208-221). -/
def splSell (r : Reads) (amountIn minOut out : U64) : Except Err (List Cpi) :=
  if amountIn.val = 0 then .error .InsufficientInput else
  match gates r with
  | .error e => .error e
  | .ok () =>
  match grossFloor minOut.val r.bps.val with
  | none => .error .TaxOverflow
  | some fl =>
  if out.val < fl ∨ out.val = 0 then .error .amm else
  match liveTax out r.bps with
  | none => .error .TaxOverflow
  | some tax =>
  if out.val < tax.val then .error .TaxOverflow else
  if out.val - tax.val = 0 then .error .InsufficientOutput else
  if out.val - tax.val < minOut.val then .error .SlippageExceeded else
  .ok [.amm .userFaction .sweepAta amountIn.val fl, .tok .sweepAta .userQuote (out.val - tax.val)]

/-! ## Semantics of the CPIs (TS-*) -/

/-- Lamports and token amounts per account (Int, so no truncation hides a shortfall). -/
structure St where
  lam : Acct → Int
  amt : Acct → Int

def upd (f : Acct → Int) (a : Acct) (d : Int) : Acct → Int := fun x => if x = a then f x + d else f x

/-- One CPI. `out` is the AMM's credit for the (single) AMM leg. -/
def step (out : Nat) (σ : St) : Cpi → St
  | .sys s d n => { σ with lam := upd (upd σ.lam s (-n)) d n }
  | .deposit _ => σ
  | .amm s d n _ =>
      { lam := upd (upd σ.lam s (if native s then -(n : Int) else 0)) d
                (if native d then (out : Int) else 0),
        amt := upd (upd σ.amt s (-n)) d out }
  | .tok s d n =>
      { lam := if native s ∧ native d then upd (upd σ.lam s (-n)) d n else σ.lam,
        amt := upd (upd σ.amt s (-n)) d n }
  | .close a d =>
      { lam := fun x => if x = a then 0 else if x = d then σ.lam d + σ.lam a else σ.lam x,
        amt := fun x => if x = a then 0 else σ.amt x }
  | .create f a n => { σ with lam := upd (upd σ.lam f (-n)) a n }
  | .init a => { σ with amt := fun x => if x = a then 0 else σ.amt x }

def run (out : Nat) (σ : St) (l : List Cpi) : St := l.foldl (step out) σ

/-- Amount debited from an account by a CPI list (what the lane asks the programs to take). -/
def debit (a : Acct) : Cpi → Nat
  | .sys s _ n => if s = a then n else 0
  | .amm s _ n _ => if s = a then n else 0
  | .tok s _ n => if s = a then n else 0
  | _ => 0

def debits (a : Acct) (l : List Cpi) : Nat := (l.map (debit a)).sum

/-- Everything the user owns in these lanes. -/
def userDebit (l : List Cpi) : Nat :=
  debits .user l + debits .userWsol l + debits .userQuote l + debits .userFaction l

theorem debits_append (a : Acct) (l1 l2 : List Cpi) :
    debits a (l1 ++ l2) = debits a l1 + debits a l2 := by
  simp [debits, List.map_append, List.sum_append]

@[simp] theorem step_sys_lam (out : Nat) (σ : St) (s d : Acct) (n : Nat) (x : Acct) :
    (step out σ (.sys s d n)).lam x =
      σ.lam x + (if x = s then -(n : Int) else 0) + (if x = d then (n : Int) else 0) := by
  simp only [step, upd]; split_ifs <;> omega

@[simp] theorem step_sys_amt (out : Nat) (σ : St) (s d : Acct) (n : Nat) :
    (step out σ (.sys s d n)).amt = σ.amt := rfl

@[simp] theorem step_deposit (out : Nat) (σ : St) (n : Nat) : step out σ (.deposit n) = σ := rfl

/-! ### Split lemmas -/

theorem split_ok (r : Reads) (src : Acct) (tax : U64) (l : List Cpi)
    (h : split r src tax = .ok l) :
    r.treasuryOk = true ∧ ∃ s c v : U64, liveSplit tax = some (s, c, v) ∧
      s.val + c.val + v.val = tax.val ∧
      l = (if 0 < s.val then [.sys src .escrow s.val, .deposit s.val] else []) ++
        (if 0 < c.val then [.sys src .carnageVault c.val] else []) ++
        (if 0 < v.val then [.sys src .treasury v.val] else []) := by
  obtain ⟨s, c, v, hs, hsum⟩ := liveSplit_eq tax
  unfold split at h
  rw [hs] at h
  by_cases ht : r.treasuryOk = true
  · simp only [ht, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases h
    exact ⟨ht, s, c, v, hs, hsum, rfl⟩
  · simp [ht] at h

/-- The split debits exactly the tax from its source and nothing from anyone else. -/
theorem split_debits (r : Reads) (src : Acct) (tax : U64) (l : List Cpi)
    (h : split r src tax = .ok l) (a : Acct) :
    debits a l = if src = a then tax.val else 0 := by
  obtain ⟨_, s, c, v, _, hsum, rfl⟩ := split_ok r src tax l h
  simp only [debits_append]
  by_cases h1 : 0 < s.val <;> by_cases h2 : 0 < c.val <;> by_cases h3 : 0 < v.val <;>
    by_cases hs : src = a <;> simp [h1, h2, h3, hs, debits, debit] <;> omega

/-! ## Target 67 (tax side): the pause gates -/

/-- With every other check passing, the gate block passes exactly when the manual pause is off
    and `slot ≥ pause_end_slot`. -/
theorem gates_ok_iff (r : Reads) (s : Nat) (hpre : r.preOk = true) (hc : r.clock = some s)
    (hpool : r.poolOk = true) :
    gates r = .ok () ↔ (r.paused = false ∧ r.pauseEnd ≤ s) := by
  unfold gates
  rw [hc]
  cases hp : r.paused <;> by_cases hs : s < r.pauseEnd <;> simp [hpre, hpool, hs] <;> omega

/-- And whatever else holds, a paused state is rejected (with the pause error, if the earlier
    checks pass). -/
theorem gates_ok_imp (r : Reads) (h : gates r = .ok ()) :
    r.paused = false ∧ ∃ s, r.clock = some s ∧ r.pauseEnd ≤ s := by
  unfold gates at h
  cases hp : r.preOk <;> cases hq : r.paused <;> simp [hp, hq] at h
  cases hc : r.clock with
  | none => simp [hc] at h
  | some s =>
    simp only [hc] at h
    by_cases hs : s < r.pauseEnd
    · simp [hs] at h
    · exact ⟨rfl, s, rfl, by omega⟩

/-- The shape every lane result has: the gate block ran and passed. -/
def PauseOk (r : Reads) : Prop := r.paused = false ∧ ∃ s, r.clock = some s ∧ r.pauseEnd ≤ s

theorem solBuy_pause (r : Reads) (a m : U64) (l : List Cpi) (h : solBuy r a m = .ok l) :
    PauseOk r := by
  unfold solBuy at h; split at h
  · cases h
  · next hg => exact gates_ok_imp r hg

theorem solBuyWsol_pause (r : Reads) (a m : U64) (n : Nat) (l : List Cpi)
    (h : solBuyWsol r a m n = .ok l) : PauseOk r := by
  unfold solBuyWsol at h; split at h
  · cases h
  · next hg => exact gates_ok_imp r hg

theorem splBuy_pause (r : Reads) (a m : U64) (o : Nat) (l : List Cpi)
    (h : splBuy r a m o = .ok l) : PauseOk r := by
  unfold splBuy at h; split at h
  · cases h
  · split at h
    · cases h
    · next hg => exact gates_ok_imp r hg

theorem solSell_pause (r : Reads) (a m o : U64) (n : Nat) (l : List Cpi)
    (h : solSell r a m o n = .ok l) : PauseOk r := by
  unfold solSell at h; split at h
  · cases h
  · next hg => exact gates_ok_imp r hg

theorem splSell_pause (r : Reads) (a m o : U64) (l : List Cpi)
    (h : splSell r a m o = .ok l) : PauseOk r := by
  unfold splSell at h; split at h
  · cases h
  · split at h
    · cases h
    · next hg => exact gates_ok_imp r hg

/-- **Target 67, tax side.** Each of the five taxed lanes, whenever it succeeds, ran with the
    manual pause off and at a slot ≥ `pause_end_slot`. (The converse, that the gate block
    passes when both hold and the other checks pass, is `gates_ok_iff`.) -/
theorem taxed_lanes_respect_pause (r : Reads) (a m o : U64) (out n : Nat) :
    (∀ l, solBuy r a m = .ok l → PauseOk r) ∧
    (∀ l, solBuyWsol r a m n = .ok l → PauseOk r) ∧
    (∀ l, splBuy r a m out = .ok l → PauseOk r) ∧
    (∀ l, solSell r a m o n = .ok l → PauseOk r) ∧
    (∀ l, splSell r a m o = .ok l → PauseOk r) :=
  ⟨solBuy_pause r a m, solBuyWsol_pause r a m n, splBuy_pause r a m out,
   solSell_pause r a m o n, splSell_pause r a m o⟩

/-! ## Target 11: the buy lanes conserve -/

/-- **Target 11, swap_sol_buy.** On success: tax + amount swapped = `amount_in`, the AMM is
    asked to take exactly `amount_in − tax`, and the CPIs debit the user's accounts by exactly
    `amount_in` in total (tax from native SOL, the rest from WSOL). -/
theorem solBuy_conserves (r : Reads) (a m : U64) (l : List Cpi) (h : solBuy r a m = .ok l) :
    ∃ tax sp, liveTax a r.bps = some tax ∧ tax.val ≤ a.val ∧ 0 < a.val - tax.val ∧
      split r .user tax = .ok sp ∧
      l = sp ++ [.amm .userWsol .userFaction (a.val - tax.val) m.val] ∧
      tax.val + (a.val - tax.val) = a.val ∧
      debits .user l = tax.val ∧ debits .userWsol l = a.val - tax.val ∧ userDebit l = a.val := by
  unfold solBuy at h
  split at h; · cases h
  split at h; · cases h
  next tax htax =>
  by_cases h1 : a.val < tax.val
  · simp [h1] at h
  simp only [h1, ite_false] at h
  by_cases h2 : a.val - tax.val = 0
  · simp [h2] at h
  simp only [h2, ite_false] at h
  split at h; · cases h
  next sp hsp =>
  cases h
  have d := split_debits r .user tax sp hsp
  have e : ∀ x, debits x (sp ++ [Cpi.amm .userWsol .userFaction (a.val - tax.val) m.val]) =
      (if Acct.user = x then tax.val else 0) + (if Acct.userWsol = x then a.val - tax.val else 0) := by
    intro x; rw [debits_append, d]; simp [debits, debit]
  refine ⟨tax, sp, htax, by omega, by omega, hsp, rfl, by omega, ?_, ?_, ?_⟩
  · rw [e]; simp
  · rw [e]; simp
  · simp only [userDebit, e]; simp; omega

/-- **Target 11, swap_sol_buy_wsol.** Same, with the tax taken as WSOL. -/
theorem solBuyWsol_conserves (r : Reads) (a m : U64) (n : Nat) (l : List Cpi)
    (h : solBuyWsol r a m n = .ok l) :
    ∃ tax, liveTax a r.bps = some tax ∧ tax.val ≤ a.val ∧ 0 < a.val - tax.val ∧
      debits .userWsol l = a.val ∧ userDebit l = a.val := by
  unfold solBuyWsol at h
  split at h; · cases h
  split at h; · cases h
  next tax htax =>
  by_cases h1 : a.val < tax.val
  · simp [h1] at h
  simp only [h1, ite_false] at h
  by_cases h2 : a.val - tax.val = 0
  · simp [h2] at h
  simp only [h2, ite_false] at h
  split at h; · cases h
  next sp hsp =>
  cases h
  have d := split_debits r .swapAuthority tax sp hsp
  have e : ∀ x, debits x ([Cpi.tok .userWsol .intermediary tax.val,
      Cpi.close .intermediary .swapAuthority] ++ sp ++
      [Cpi.create .swapAuthority .intermediary n, Cpi.init .intermediary,
       Cpi.amm .userWsol .userFaction (a.val - tax.val) m.val]) =
      (if Acct.userWsol = x then tax.val else 0) + (if Acct.swapAuthority = x then tax.val else 0) +
      (if Acct.userWsol = x then a.val - tax.val else 0) := by
    intro x; rw [debits_append, debits_append, d]; simp [debits, debit]
  refine ⟨tax, htax, by omega, by omega, ?_, ?_⟩
  · rw [e]; simp; omega
  · simp only [userDebit, e]; simp; omega

/-- **Target 11, swap_spl_buy.** Same: tax to the sweep ATA plus the AMM input, both from the
    user's quote account, add up to `amount_in`. -/
theorem splBuy_conserves (r : Reads) (a m : U64) (o : Nat) (l : List Cpi)
    (h : splBuy r a m o = .ok l) :
    ∃ tax, liveTax a r.bps = some tax ∧ tax.val ≤ a.val ∧ 0 < a.val - tax.val ∧
      l = [.tok .userQuote .sweepAta tax.val,
           .amm .userQuote .userFaction (a.val - tax.val) m.val] ∧
      debits .userQuote l = a.val ∧ userDebit l = a.val := by
  unfold splBuy at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  next tax htax =>
  by_cases h1 : a.val < tax.val
  · simp [h1] at h
  simp only [h1, ite_false] at h
  by_cases h2 : a.val - tax.val = 0
  · simp [h2] at h
  simp only [h2, ite_false] at h
  by_cases h3 : o < m.val
  · simp [h3] at h
  simp only [h3, ite_false] at h
  cases h
  refine ⟨tax, htax, by omega, by omega, rfl, ?_, ?_⟩ <;>
    simp [userDebit, debits, debit] <;> omega

/-! ## Target 12: the SOL sell lane conserves -/

/-- The state the sell starts from, at the six accounts that move. -/
def SellStart (σ : St) (L W A : Int) : Prop :=
  σ.lam .intermediary = L ∧ σ.amt .intermediary = W ∧ σ.lam .swapAuthority = A

/-- `gross = wsol_after − wsol_before` across the AMM CPI is the AMM's credit (only the AMM CPI
    runs between the two reads, swap_sol_sell.rs:171-295). -/
theorem sell_gross_is_diff (out n fl : Nat) (σ : St) :
    (step out σ (.amm .userFaction .intermediary n fl)).amt .intermediary =
      σ.amt .intermediary + out := by
  simp [step, upd]

theorem run_append (out : Nat) (σ : St) (l1 l2 : List Cpi) :
    run out σ (l1 ++ l2) = run out (run out σ l1) l2 := by
  simp [run, List.foldl_append]

/-- The split's effect on lamports: the source pays the tax; escrow, Carnage vault and treasury
    receive their portions; nothing else moves. -/
theorem split_run (r : Reads) (src : Acct) (tax : U64) (sp : List Cpi)
    (h : split r src tax = .ok sp) (hsrc : src ≠ .escrow ∧ src ≠ .carnageVault ∧ src ≠ .treasury)
    (out : Nat) (σ : St) :
    ∃ s c v : U64, liveSplit tax = some (s, c, v) ∧ s.val + c.val + v.val = tax.val ∧
      (run out σ sp).amt = σ.amt ∧
      ∀ x, (run out σ sp).lam x =
        σ.lam x + (if x = src then -(tax.val : Int) else 0) +
          (if x = .escrow then (s.val : Int) else 0) +
          (if x = .carnageVault then (c.val : Int) else 0) +
          (if x = .treasury then (v.val : Int) else 0) := by
  obtain ⟨_, s, c, v, hs, hsum, rfl⟩ := split_ok r src tax sp h
  obtain ⟨n1, n2, n3⟩ := hsrc
  refine ⟨s, c, v, hs, hsum, ?_, ?_⟩
  · by_cases h1 : 0 < s.val <;> by_cases h2 : 0 < c.val <;> by_cases h3 : 0 < v.val <;>
      simp [h1, h2, h3, run]
  · intro x
    by_cases h1 : 0 < s.val <;> by_cases h2 : 0 < c.val <;> by_cases h3 : 0 < v.val <;>
      simp only [h1, h2, h3, ite_true, ite_false, run, List.nil_append, List.append_nil,
        List.cons_append, List.foldl_cons, List.foldl_nil, step_sys_lam, step_deposit] <;>
      cases x <;> simp [Ne.symm n1, Ne.symm n2, Ne.symm n3] <;> (try split_ifs) <;> omega

theorem fin_create_init (out n : Nat) (τ : St) :
    run out τ [Cpi.create .swapAuthority .intermediary n, Cpi.init .intermediary] =
      { lam := upd (upd τ.lam .swapAuthority (-(n : Int))) .intermediary (n : Int),
        amt := fun x => if x = .intermediary then 0 else τ.amt x } := rfl

theorem fin_create_init_amm (out n k m : Nat) (τ : St) :
    run out τ [Cpi.create .swapAuthority .intermediary n, Cpi.init .intermediary,
      Cpi.amm .userWsol .userFaction k m] =
      step out (St.mk (upd (upd τ.lam .swapAuthority (-(n : Int))) .intermediary (n : Int))
        (fun x => if x = .intermediary then 0 else τ.amt x))
        (Cpi.amm .userWsol .userFaction k m) := rfl

theorem solSell_ok (r : Reads) (a m o : U64) (n : Nat) (l : List Cpi)
    (h : solSell r a m o n = .ok l) :
    ∃ fl tax sp, liveTax o r.bps = some tax ∧ tax.val ≤ o.val ∧ 0 < o.val - tax.val ∧
      m.val ≤ o.val - tax.val ∧ 0 < o.val ∧ fl ≤ o.val ∧
      split r .swapAuthority tax = .ok sp ∧
      l = [.amm .userFaction .intermediary a.val fl,
        .tok .intermediary .userWsol (o.val - tax.val), .close .intermediary .swapAuthority] ++
        sp ++ [.create .swapAuthority .intermediary n, .init .intermediary] := by
  unfold solSell at h
  split at h; · cases h
  split at h; · cases h
  next fl hfl =>
  by_cases h0 : o.val < fl ∨ o.val = 0
  · simp [h0] at h
  simp only [h0, ite_false] at h
  split at h; · cases h
  next tax htax =>
  by_cases h1 : o.val < tax.val
  · simp [h1] at h
  simp only [h1, ite_false] at h
  by_cases h2 : o.val - tax.val = 0
  · simp [h2] at h
  simp only [h2, ite_false] at h
  by_cases h3 : o.val - tax.val < m.val
  · simp [h3] at h
  simp only [h3, ite_false] at h
  split at h; · cases h
  next sp hsp =>
  cases h
  exact ⟨fl, tax, sp, htax, by omega, by omega, by omega, by omega, by omega, hsp, rfl⟩

/-- **Target 12.** On success, with the AMM crediting `out` = gross: net + tax = gross; the
    user's WSOL account gets exactly net; the intermediary ends with 0 WSOL and exactly
    `rentNew` lamports; the escrow, Carnage vault and treasury get the three portions, which add
    up to the tax; and swap_authority ends with `A + L − rentNew`, where `L` is what the
    intermediary held (in lamports) before the sell. -/
theorem solSell_conserves (r : Reads) (a m o : U64) (n : Nat) (l : List Cpi)
    (h : solSell r a m o n = .ok l) (σ : St) (L W A : Int) (hσ : SellStart σ L W A) :
    ∃ tax, liveTax o r.bps = some tax ∧
      (o.val - tax.val) + tax.val = o.val ∧
      (run o.val σ l).amt .userWsol = σ.amt .userWsol + (o.val - tax.val : Nat) ∧
      (run o.val σ l).amt .intermediary = 0 ∧
      (run o.val σ l).lam .intermediary = n ∧
      (run o.val σ l).lam .swapAuthority = A + L - n ∧
      (run o.val σ l).lam .escrow + (run o.val σ l).lam .carnageVault +
        (run o.val σ l).lam .treasury =
        σ.lam .escrow + σ.lam .carnageVault + σ.lam .treasury + tax.val := by
  obtain ⟨fl, tax, sp, htax, hle, hpos, _, _, _, hsp, rfl⟩ := solSell_ok r a m o n l h
  obtain ⟨hL, hW, hA⟩ := hσ
  refine ⟨tax, htax, by omega, ?_⟩
  rw [run_append, run_append]
  set σ1 := run o.val σ [.amm .userFaction .intermediary a.val fl,
        .tok .intermediary .userWsol (o.val - tax.val), .close .intermediary .swapAuthority]
  obtain ⟨s, c, v, _, hsum, hamt, hlam⟩ :=
    split_run r .swapAuthority tax sp hsp (by simp) o.val σ1
  have e1 : σ1.amt = fun x => if x = .intermediary then 0 else
      if x = .userWsol then σ.amt .userWsol + (o.val - tax.val : Nat)
      else if x = .userFaction then σ.amt .userFaction - a.val else σ.amt x := by
    funext x; cases x <;> simp [σ1, run, step, upd, native] <;> ring
  have e2 : ∀ x, σ1.lam x = if x = .intermediary then 0 else
      if x = .swapAuthority then σ.lam .swapAuthority + (σ.lam .intermediary + o.val - (o.val - tax.val : Nat))
      else if x = .userWsol then σ.lam .userWsol + (o.val - tax.val : Nat) else σ.lam x := by
    intro x; cases x <;> simp [σ1, run, step, upd, native] <;> ring
  rw [fin_create_init]
  refine ⟨?_, by simp, ?_, ?_, ?_⟩
  · simp only [hamt, e1]; simp
  · simp only [upd, hlam, e2]; simp
  · simp only [upd, hlam, e2]; simp [hL, hA]; omega
  · simp only [upd, hlam, e2]; simp; omega

/-- **Target 12, swap_authority restored.** If the intermediary held exactly the rent it is
    re-created with (`L = rentNew`; true after every sell and every WSOL buy, as they both end by
    re-creating it at `rentNew`, and unchanged while `Rent` is unchanged and nobody sends it raw
    lamports), swap_authority ends with exactly the lamports it started with. A donation
    (`L > rentNew`) is swept to swap_authority: a gain, never a loss. -/
theorem solSell_sa_restored (r : Reads) (a m o : U64) (n : Nat) (l : List Cpi)
    (h : solSell r a m o n = .ok l) (σ : St) (W A : Int)
    (hσ : SellStart σ n W A) :
    (run o.val σ l).lam .swapAuthority = A ∧ (run o.val σ l).lam .intermediary = n ∧
      (run o.val σ l).amt .intermediary = 0 := by
  obtain ⟨_, _, _, _, hi, hl, hsa, _⟩ := solSell_conserves r a m o n l h σ n W A hσ
  exact ⟨by rw [hsa]; ring, hl, hi⟩

/-- The same cycle for the WSOL buy (swap_sol_buy_wsol.rs:162-248): swap_authority ends with
    `A + L − rentNew`, the intermediary with 0 WSOL and `rentNew` lamports. -/
theorem solBuyWsol_cycle (r : Reads) (a m : U64) (n : Nat) (l : List Cpi)
    (h : solBuyWsol r a m n = .ok l) (out : Nat) (σ : St) (L W A : Int)
    (hσ : SellStart σ L W A) :
    (run out σ l).lam .swapAuthority = A + L - n ∧ (run out σ l).lam .intermediary = n ∧
      (run out σ l).amt .intermediary = 0 := by
  unfold solBuyWsol at h
  split at h; · cases h
  split at h; · cases h
  next tax htax =>
  by_cases h1 : a.val < tax.val
  · simp [h1] at h
  simp only [h1, ite_false] at h
  by_cases h2 : a.val - tax.val = 0
  · simp [h2] at h
  simp only [h2, ite_false] at h
  split at h; · cases h
  next sp hsp =>
  cases h
  obtain ⟨hL, hW, hA⟩ := hσ
  rw [run_append, run_append]
  set σ1 := run out σ [.tok .userWsol .intermediary tax.val, .close .intermediary .swapAuthority]
  obtain ⟨s, c, v, _, hsum, hamt, hlam⟩ :=
    split_run r .swapAuthority tax sp hsp (by simp) out σ1
  have e1 : σ1.amt .intermediary = 0 := by simp [σ1, run, step, upd]
  have e2 : σ1.lam .intermediary = 0 := by simp [σ1, run, step, upd]
  have e3 : σ1.lam .swapAuthority = σ.lam .swapAuthority + σ.lam .intermediary + tax.val := by
    simp [σ1, run, step, upd, native]; ring
  rw [fin_create_init_amm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [step, upd, native, hlam, e3]; simp [hL, hA]; omega
  · simp only [step, upd, native, hlam, e2]; simp
  · simp [step, upd, native]

/-! ## Target 13: the SPL sell never forwards more than it received -/

theorem splSell_ok (r : Reads) (a m o : U64) (l : List Cpi) (h : splSell r a m o = .ok l) :
    ∃ fl tax, liveTax o r.bps = some tax ∧ tax.val ≤ o.val ∧ 0 < o.val - tax.val ∧
      m.val ≤ o.val - tax.val ∧ 0 < o.val ∧ 0 < a.val ∧
      l = [.amm .userFaction .sweepAta a.val fl, .tok .sweepAta .userQuote (o.val - tax.val)] := by
  unfold splSell at h
  split at h; · cases h
  next ha =>
  split at h; · cases h
  split at h; · cases h
  next fl hfl =>
  by_cases h0 : o.val < fl ∨ o.val = 0
  · simp [h0] at h
  simp only [h0, ite_false] at h
  split at h; · cases h
  next tax htax =>
  by_cases h1 : o.val < tax.val
  · simp [h1] at h
  simp only [h1, ite_false] at h
  by_cases h2 : o.val - tax.val = 0
  · simp [h2] at h
  simp only [h2, ite_false] at h
  by_cases h3 : o.val - tax.val < m.val
  · simp [h3] at h
  simp only [h3, ite_false] at h
  cases h
  exact ⟨fl, tax, htax, by omega, by omega, by omega, by omega, by omega, rfl⟩

/-- **Target 13.** On success the only debit of the sweep ATA is the forwarded net, net ≤ gross
    (the AMM's credit in the same instruction), and the sweep ATA ends with exactly
    `before + tax ≥ before`: swept tax from earlier swaps is never touched. -/
theorem splSell_never_overforwards (r : Reads) (a m o : U64) (l : List Cpi)
    (h : splSell r a m o = .ok l) (σ : St) :
    ∃ tax, liveTax o r.bps = some tax ∧
      debits .sweepAta l = o.val - tax.val ∧ o.val - tax.val ≤ o.val ∧
      (run o.val σ l).amt .sweepAta = σ.amt .sweepAta + tax.val ∧
      σ.amt .sweepAta ≤ (run o.val σ l).amt .sweepAta := by
  obtain ⟨fl, tax, htax, hle, _, _, _, _, rfl⟩ := splSell_ok r a m o l h
  refine ⟨tax, htax, by simp [debits, debit], by omega, ?_, ?_⟩ <;>
    simp [run, step, upd, native] <;> omega

/-! ## Target 23 at handler level -/

theorem gates_err (r : Reads) (e : Err) (h : gates r = .error e) :
    e = .pre ∨ e = .TradingPauseActive ∨ e = .EpochPauseActive ∨ e = .pool := by
  unfold gates at h
  by_cases hp : r.preOk = true
  · by_cases hq : r.paused = true
    · simp [hp, hq] at h; subst h; simp
    · cases hc : r.clock with
      | none => simp [hp, hq, hc] at h; subst h; simp
      | some s =>
        by_cases hs : s < r.pauseEnd
        · simp [hp, hq, hc, hs] at h; subst h; simp
        · by_cases hpo : r.poolOk = true
          · simp [hp, hq, hc, hs, hpo] at h
          · simp [hp, hq, hc, hs, hpo] at h; subst h; simp
  · simp [hp] at h; subst h; simp

theorem split_err (r : Reads) (src : Acct) (tax : U64) (e : Err)
    (h : split r src tax = .error e) : e = .InvalidTreasury := by
  obtain ⟨s, c, v, hs, _⟩ := liveSplit_eq tax
  unfold split at h; rw [hs] at h
  cases ht : r.treasuryOk <;> simp [ht] at h; exact h.symm

/-- The buy lanes, at a live rate and an input ≥ 1, can only fail with a gate error or the
    treasury check. -/
theorem solBuy_err (r : Reads) (hb : LiveRate r.bps) (a m : U64) (ha : 1 ≤ a.val) (e : Err)
    (h : solBuy r a m = .error e) :
    e = .pre ∨ e = .TradingPauseActive ∨ e = .EpochPauseActive ∨ e = .pool ∨
      e = .InvalidTreasury := by
  obtain ⟨t, ht, -, hle, hpos⟩ := live_after_tax_pos a r.bps hb ha
  have hT : liveTax a r.bps = some t := liveTax_of _ _ _ ht
  unfold solBuy at h
  cases hg : gates r with
  | error e' => simp only [hg] at h; cases h; have := gates_err r _ hg; tauto
  | ok u =>
    simp only [hg, hT] at h
    rw [if_neg (by omega), if_neg (by omega)] at h
    cases hs : split r .user t with
    | error e' => simp only [hs] at h; cases h; have := split_err r _ _ _ hs; tauto
    | ok sp => simp only [hs] at h; cases h

theorem solBuyWsol_err (r : Reads) (hb : LiveRate r.bps) (a m : U64) (ha : 1 ≤ a.val) (n : Nat)
    (e : Err) (h : solBuyWsol r a m n = .error e) :
    e = .pre ∨ e = .TradingPauseActive ∨ e = .EpochPauseActive ∨ e = .pool ∨
      e = .InvalidTreasury := by
  obtain ⟨t, ht, -, hle, hpos⟩ := live_after_tax_pos a r.bps hb ha
  have hT : liveTax a r.bps = some t := liveTax_of _ _ _ ht
  unfold solBuyWsol at h
  cases hg : gates r with
  | error e' => simp only [hg] at h; cases h; have := gates_err r _ hg; tauto
  | ok u =>
    simp only [hg, hT] at h
    rw [if_neg (by omega), if_neg (by omega)] at h
    cases hs : split r .swapAuthority t with
    | error e' => simp only [hs] at h; cases h; have := split_err r _ _ _ hs; tauto
    | ok sp => simp only [hs] at h; cases h

theorem splBuy_err (r : Reads) (hb : LiveRate r.bps) (a m : U64) (ha : 1 ≤ a.val) (o : Nat)
    (e : Err) (h : splBuy r a m o = .error e) :
    e = .pre ∨ e = .TradingPauseActive ∨ e = .EpochPauseActive ∨ e = .pool ∨
      e = .SlippageExceeded := by
  obtain ⟨t, ht, -, hle, hpos⟩ := live_after_tax_pos a r.bps hb ha
  have hT : liveTax a r.bps = some t := liveTax_of _ _ _ ht
  unfold splBuy at h
  rw [if_neg (by omega)] at h
  cases hg : gates r with
  | error e' => simp only [hg] at h; cases h; have := gates_err r _ hg; tauto
  | ok u =>
    simp only [hg, hT] at h
    rw [if_neg (by omega), if_neg (by omega)] at h
    by_cases ho : o < m.val
    · rw [if_pos ho] at h; cases h; tauto
    · rw [if_neg ho] at h; cases h

/-- **Target 23 (buy lanes).** At every live rate, for every input ≥ 1, none of the three buy
    lanes can fail with `InsufficientInput` or with `TaxOverflow`. -/
theorem buys_never_insufficient (r : Reads) (hb : LiveRate r.bps) (a m : U64) (ha : 1 ≤ a.val)
    (n o : Nat) :
    solBuy r a m ≠ .error .InsufficientInput ∧ solBuy r a m ≠ .error .TaxOverflow ∧
    solBuyWsol r a m n ≠ .error .InsufficientInput ∧ solBuyWsol r a m n ≠ .error .TaxOverflow ∧
    splBuy r a m o ≠ .error .InsufficientInput ∧ splBuy r a m o ≠ .error .TaxOverflow := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := solBuy_err r hb a m ha _ h; simp at this
  · have := solBuy_err r hb a m ha _ h; simp at this
  · have := solBuyWsol_err r hb a m ha n _ h; simp at this
  · have := solBuyWsol_err r hb a m ha n _ h; simp at this
  · have := splBuy_err r hb a m ha o _ h; simp at this
  · have := splBuy_err r hb a m ha o _ h; simp at this

theorem solSell_err (r : Reads) (hb : LiveRate r.bps) (a m o : U64) (ho : 1 ≤ o.val) (n : Nat)
    (e : Err) (h : solSell r a m o n = .error e) :
    e = .pre ∨ e = .TradingPauseActive ∨ e = .EpochPauseActive ∨ e = .pool ∨
      e = .TaxOverflow ∨ e = .amm ∨ e = .SlippageExceeded ∨ e = .InvalidTreasury := by
  obtain ⟨t, ht, -, hle, hpos⟩ := live_after_tax_pos o r.bps hb ho
  have hT : liveTax o r.bps = some t := liveTax_of _ _ _ ht
  unfold solSell at h
  cases hg : gates r with
  | error e' => simp only [hg] at h; cases h; have := gates_err r _ hg; tauto
  | ok u =>
    simp only [hg] at h
    cases hf : grossFloor m.val r.bps.val with
    | none => simp only [hf] at h; cases h; tauto
    | some fl =>
      simp only [hf] at h
      by_cases h0 : o.val < fl ∨ o.val = 0
      · rw [if_pos h0] at h; cases h; tauto
      rw [if_neg h0] at h
      simp only [hT] at h
      rw [if_neg (by omega), if_neg (by omega)] at h
      by_cases h3 : o.val - t.val < m.val
      · rw [if_pos h3] at h; cases h; tauto
      rw [if_neg h3] at h
      cases hs : split r .swapAuthority t with
      | error e' => simp only [hs] at h; cases h; have := split_err r _ _ _ hs; tauto
      | ok sp => simp only [hs] at h; cases h

theorem splSell_err (r : Reads) (hb : LiveRate r.bps) (a m o : U64) (ho : 1 ≤ o.val)
    (e : Err) (h : splSell r a m o = .error e) :
    e = .InsufficientInput ∨ e = .pre ∨ e = .TradingPauseActive ∨ e = .EpochPauseActive ∨
      e = .pool ∨ e = .TaxOverflow ∨ e = .amm ∨ e = .SlippageExceeded := by
  obtain ⟨t, ht, -, hle, hpos⟩ := live_after_tax_pos o r.bps hb ho
  have hT : liveTax o r.bps = some t := liveTax_of _ _ _ ht
  unfold splSell at h
  by_cases hz : a.val = 0
  · rw [if_pos hz] at h; cases h; tauto
  rw [if_neg hz] at h
  cases hg : gates r with
  | error e' => simp only [hg] at h; cases h; have := gates_err r _ hg; tauto
  | ok u =>
    simp only [hg] at h
    cases hf : grossFloor m.val r.bps.val with
    | none => simp only [hf] at h; cases h; tauto
    | some fl =>
      simp only [hf] at h
      by_cases h0 : o.val < fl ∨ o.val = 0
      · rw [if_pos h0] at h; cases h; tauto
      rw [if_neg h0] at h
      simp only [hT] at h
      rw [if_neg (by omega), if_neg (by omega)] at h
      by_cases h3 : o.val - t.val < m.val
      · rw [if_pos h3] at h; cases h; tauto
      rw [if_neg h3] at h; cases h

/-- **Target 23 (sell lanes).** At every live rate, whenever the AMM credits a gross ≥ 1 (it
    always does on success, TS-AMM), neither sell lane can fail with `InsufficientOutput`. -/
theorem sells_never_insufficient (r : Reads) (hb : LiveRate r.bps) (a m o : U64)
    (ho : 1 ≤ o.val) (n : Nat) :
    solSell r a m o n ≠ .error .InsufficientOutput ∧ splSell r a m o ≠ .error .InsufficientOutput := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := solSell_err r hb a m o ho n _ h; simp at this
  · have := splSell_err r hb a m o ho _ h; simp at this

/-! ## Target 67 (epoch side): consume never shortens the pause -/

/-- The consume write (consume_randomness.rs:102-105, transcribed by the Carnage batch as
    `FffProofs.Carnage.pauseEnd`) never shortens a running pause and always reaches
    `slot + pause_slots`. (Target 67, epoch side.) -/
theorem consume_never_shortens (cur slot p e : Nat) (h : FffProofs.Carnage.pauseEnd cur slot p = some e) :
    cur ≤ e ∧ slot + p ≤ e := by
  unfold FffProofs.Carnage.pauseEnd at h
  split at h
  · cases h; omega
  · cases h

/-! ## Non-vacuity: every lane can succeed -/

/-- A reads record that passes every gate, at a live rate (300 bps). -/
def okReads : Reads :=
  { preOk := true, paused := false, pauseEnd := 10, clock := some 10, poolOk := true,
    bps := 300#u16, treasuryOk := true }

theorem okReads_live : LiveRate okReads.bps := by simp [okReads, LiveRate]

theorem lanes_reachable :
    (∃ l, solBuy okReads 1000000#u64 0#u64 = .ok l) ∧
    (∃ l, solBuyWsol okReads 1000000#u64 0#u64 2039280 = .ok l) ∧
    (∃ l, splBuy okReads 1000000#u64 0#u64 5 = .ok l) ∧
    (∃ l, solSell okReads 1000#u64 0#u64 1000000#u64 2039280 = .ok l) ∧
    (∃ l, splSell okReads 1000#u64 0#u64 1000000#u64 = .ok l) := by
  have hb := okReads_live
  obtain ⟨t1, h1, v1, -, p1⟩ := live_after_tax_pos 1000000#u64 okReads.bps hb (by decide)
  have T1 : liveTax 1000000#u64 okReads.bps = some t1 := liveTax_of _ _ _ h1
  have hbv : okReads.bps.val = 300 := rfl
  have tv : t1.val = 30000 := by rw [v1, hbv]; rfl
  obtain ⟨s, c, v, hs, _⟩ := liveSplit_eq t1
  have hg : gates okReads = .ok () := by decide
  have hf : grossFloor 0 okReads.bps.val = some 0 := by simp [grossFloor]
  have sp : ∃ l, split okReads .user t1 = .ok l := by unfold split; simp [hs, okReads]
  have sp2 : ∃ l, split okReads .swapAuthority t1 = .ok l := by
    unfold split; simp [hs, okReads]
  obtain ⟨l1, hl1⟩ := sp
  obtain ⟨l2, hl2⟩ := sp2
  have e1 : (1000000#u64 : U64).val = 1000000 := rfl
  have e2 : (1000#u64 : U64).val = 1000 := rfl
  have e0 : (0#u64 : U64).val = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold solBuy; simp [hg, T1, e1, tv, hl1]
  · unfold solBuyWsol; simp [hg, T1, e1, tv, hl2]
  · unfold splBuy; simp [hg, T1, e1, e0, tv]
  · unfold solSell; simp [hg, hf, T1, e1, e0, tv, hl2]
  · unfold splSell; simp [hg, hf, T1, e1, e2, e0, tv]

/-- The pause gates are not vacuous either: the same reads one slot early are refused. -/
theorem pause_refuses_one_slot_early :
    gates { okReads with clock := some 9 } = .error .EpochPauseActive ∧
    gates { okReads with paused := true } = .error .TradingPauseActive := by
  decide

end
end FffProofs.TaxLanes
