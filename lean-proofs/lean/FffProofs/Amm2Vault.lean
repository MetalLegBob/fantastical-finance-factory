/- Target 15: every pool's vaults hold at least its stored reserves after every AMM instruction.

   The live handlers are machine-translated, but the token CPI helpers they call are opaque
   (gaps A32, A33): the Lean model has no token balances. As in `TokenVault.lean` (target 7),
   this file adds them as a separate **ledger** and states what the token programs do to it.

   ## Assumption TOK (the token-program spec, SPL Token and Token-2022)
   When `transfer_t22_checked` or `transfer_spl` returns Ok for (src, mint, dst, authority,
   amount), the ledger after the call is related to the one before by `TransferOk`:
   * src and dst hold `mint`; src holds at least `amount`;
   * the authority is src's owner or src's delegate;
   * if src = dst nothing moves; otherwise src loses exactly `amount`, dst gains exactly
     `amount`, and no other balance changes;
   * no account's mint or owner changes; only src's delegate can change, and only to none.
   This is the `TransferOk` of `TokenVault.lean` (checked there against Token-2022
   `process_transfer`; SPL Token's `process_transfer` has the same checks and effects). It needs
   the mint to take no transfer fee: every AMM value-moving handler calls the live
   `validate_amount_preserving_mint` on both mints first (gap A31, opaque; the inversions record
   that it returned Ok), and TOK is assumed only for such mints. A transfer hook runs after the
   balances move and can only reject (as in `TokenVault.lean`).

   ## Assumption EXT (everything else)
   Moving tokens out of a vault needs its owner's or delegate's signature. Every vault is owned
   by its pool PDA with no delegate (`token::authority = pool` at init). Only the AMM can sign for
   its pool PDA, and it does so only in the output legs of a swap and in a remove on that same
   pool (seeds ["pool", mint_a, mint_b, bump]; `remove_ok_inv`, `swap_ok_inv_*`). So any other
   transaction leaves each vault's mint, owner and delegate as they are and never lowers its
   balance (`ExtStep`). **This excludes issuer actions**: a permanent delegate (DEC-240) or a
   freeze/pause authority acts outside this rule.

   ## Anchor account checks (assumed, as in every handler theorem, S5)
   The vault accounts passed are the pool's stored vaults (`vault_a.key() == pool.vault_a`
   constraints); the pool account is the pool PDA `P`; the user, wallet or admin who signs a
   deposit is not `P` (a PDA cannot sign a transaction). At init, Anchor creates both vaults
   empty, holding mint a / mint b, owned by `P`, with no delegate (INIT-VAULT). -/
import FffProofs.Amm2Basic
open Aeneas Aeneas.Std Result fff_amm

namespace FffProofs.Amm.Vault
open FffProofs.Amm

abbrev Pubkey := anchor_lang.Pubkey

/-- One token account, as far as the proof needs it. -/
structure TokAcct where
  mint : Pubkey
  owner : Pubkey
  delegate : Option Pubkey
  amount : Nat

abbrev Ledger := Pubkey → TokAcct

/-- Assumption TOK: a successful transfer of `amt` from `src` to `dst` (see the header). -/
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

/-- Mint and owner of one account carried from `L` to `L'`, and "no delegate" kept. -/
def Meta (L L' : Ledger) (V : Pubkey) : Prop :=
  (L' V).mint = (L V).mint ∧ (L' V).owner = (L V).owner ∧
  ((L V).delegate = none → (L' V).delegate = none)

/-- A transfer keeps every account's mint and owner, and never gives a delegate. -/
theorem meta_all (L L' : Ledger) (src mint dst auth : Pubkey) (amt : Nat)
    (hT : TransferOk L L' src mint dst auth amt) (k : Pubkey) : Meta L L' k := by
  obtain ⟨-, -, -, -, hmo, hdl, -⟩ := hT
  refine ⟨(hmo k).1, (hmo k).2, fun hd => ?_⟩
  rcases hdl k with h | ⟨-, h⟩
  · rw [h, hd]
  · exact h

/-- A deposit into vault `V` (owned by `P`, no delegate) signed by someone other than `P`:
    `V` gains exactly `amt`, and an account `W` on another mint is untouched. -/
theorem leg_into (L L' : Ledger) (src mint dst auth V W P : Pubkey) (amt : Nat)
    (hT : TransferOk L L' src mint dst auth amt) (hdst : dst = V) (hown : (L V).owner = P)
    (hdel : (L V).delegate = none) (hauth : auth ≠ P) (hmw : (L W).mint ≠ (L V).mint) :
    (L' V).amount = (L V).amount + amt ∧ (L' W).amount = (L W).amount ∧ (L V).mint = mint := by
  obtain ⟨hsm, hdm, -, hau, -, -, ham⟩ := hT
  subst hdst
  have hsV : src ≠ dst := by
    intro e; subst e
    rcases hau with h | h
    · exact hauth (h.trans hown)
    · rw [hdel] at h; cases h
  have hWs : W ≠ src := by intro e; subst e; exact hmw (hsm.trans hdm.symm)
  have hWd : W ≠ dst := by intro e; subst e; exact hmw rfl
  refine ⟨?_, ?_, hdm⟩
  · rw [ham]; simp [hsV, Ne.symm hsV]
  · rw [ham]; simp [hsV, hWs, hWd]

/-- A payout from vault `V`: `V` loses at most `amt` (exactly `amt` unless it pays itself), and
    an account `W` on another mint is untouched. -/
theorem leg_out_of (L L' : Ledger) (src mint dst auth V W : Pubkey) (amt : Nat)
    (hT : TransferOk L L' src mint dst auth amt) (hsrc : src = V)
    (hmw : (L W).mint ≠ (L V).mint) :
    (L V).amount - amt ≤ (L' V).amount ∧ amt ≤ (L V).amount ∧ (L' W).amount = (L W).amount ∧
    (L V).mint = mint := by
  obtain ⟨hsm, hdm, hle, -, -, -, ham⟩ := hT
  subst hsrc
  have hWs : W ≠ src := by intro e; subst e; exact hmw rfl
  have hWd : W ≠ dst := by intro e; subst e; exact hmw (hdm.trans hsm.symm)
  refine ⟨?_, hle, ?_, hsm⟩
  · rw [ham]; by_cases e : src = dst <;> simp [e]
  · rw [ham]; by_cases e : src = dst <;> simp [e, hWs, hWd]

/-! ## The invariant -/

/-- The vault accounts of pool record `d`: on its two (different) mints, owned by the pool PDA
    `P`, with no delegate. -/
def VMeta (L : Ledger) (P : Pubkey) (d : state.pool.PoolState) : Prop :=
  d.mint_a ≠ d.mint_b ∧ (L d.vault_a).mint = d.mint_a ∧ (L d.vault_b).mint = d.mint_b ∧
  (L d.vault_a).owner = P ∧ (L d.vault_b).owner = P ∧
  (L d.vault_a).delegate = none ∧ (L d.vault_b).delegate = none

/-- **The target-15 invariant**: `VMeta`, and each vault holds at least its stored reserve, up to
    a shortfall `Da` / `Db` (0 for target 15). -/
def VaultsOk (L : Ledger) (P : Pubkey) (d : state.pool.PoolState) (Da Db : Nat) : Prop :=
  VMeta L P d ∧ d.reserve_a.val ≤ (L d.vault_a).amount + Da ∧
  d.reserve_b.val ≤ (L d.vault_b).amount + Db

theorem vmeta_step (L L' : Ledger) (P : Pubkey) (d : state.pool.PoolState)
    (src mint dst auth : Pubkey) (amt : Nat)
    (hT : TransferOk L L' src mint dst auth amt) (hm : VMeta L P d) : VMeta L' P d := by
  obtain ⟨hne, hma, hmb, hoa, hob, hda, hdb⟩ := hm
  obtain ⟨ma, oa, da⟩ := meta_all L L' src mint dst auth amt hT d.vault_a
  obtain ⟨mb, ob, db⟩ := meta_all L L' src mint dst auth amt hT d.vault_b
  exact ⟨hne, ma.trans hma, mb.trans hmb, oa.trans hoa, ob.trans hob, da hda, db hdb⟩

/-- Both token-program branches of one CPI leg, as the handler inversions state them. -/
def LegOk (tpk : Pubkey) (tp src mint dst auth : anchor_lang.AccountInfoData) (amt : U64)
    (dec : U8) (seeds : Slice (Slice (Slice U8))) (rem : Slice anchor_lang.AccountInfoData) :
    Prop :=
  (tpk = T22ID → helpers.transfers.transfer_t22_checked tp src mint dst auth amt dec seeds rem =
    ok (.Ok ())) ∧
  (tpk ≠ T22ID → helpers.transfers.transfer_spl tp src mint dst auth amt dec seeds = ok (.Ok ()))

/-! ## Swap -/

/-- Target 15 on the live `swap_sol_pool`, A→B. The input leg (user → vault A, `amount_in`) and
    the output leg (vault B → user, the computed `amount_out`, signed by the pool PDA) move the
    ledger as TOK allows; then the vaults still cover the new reserves. The output-leg
    hypothesis is required only for the call the handler made whose amount matches what left
    reserve_b (the inversion pins it, so exactly one amount qualifies). -/
theorem swap_atob_keeps_vaults (ctx ctx' : SwapCtx) (amt mo : U64) (P : Pubkey) (Da Db : Nat)
    (L L1 L2 : Ledger)
    (h : instructions.swap_sol_pool.handler ctx amt .AtoB mo = ok (.Ok (), ctx'))
    (hU : ctx.accounts.user.info.key ≠ P)
    (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
    (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
    (hin : TransferOk L L1 ctx.accounts.user_token_a.info.key ctx.accounts.mint_a.info.key
      ctx.accounts.vault_a.info.key ctx.accounts.user.info.key amt.val)
    (hout : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_b
        ctx.accounts.token_program_b.info ctx.accounts.vault_b.info ctx.accounts.mint_b.info
        ctx.accounts.user_token_b.info ctx.accounts.pool.info a ctx.accounts.mint_b.decimals
        (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts →
      ctx'.accounts.pool.data.reserve_b.val + a.val = ctx.accounts.pool.data.reserve_b.val →
      TransferOk L1 L2 ctx.accounts.vault_b.info.key ctx.accounts.mint_b.info.key
        ctx.accounts.user_token_b.info.key ctx.accounts.pool.info.key a.val)
    (hinv : VaultsOk L P ctx.accounts.pool.data Da Db) :
    VaultsOk L2 P ctx'.accounts.pool.data Da Db := by
  obtain ⟨_e, out, ra', rb', -, -, -, -, -, -, hadd, hsub, hd, -, -, ho1, ho2, -⟩ :=
    swap_ok_inv_atob ctx ctx' amt mo h
  have e1 := U64.checked_add_some _ _ _ hadd
  obtain ⟨le2, e2⟩ := U64.checked_sub_some _ _ _ hsub
  have hT2 := hout out ⟨ho1, ho2⟩ (by rw [hd]; simp only; omega)
  obtain ⟨hm, hra, hrb⟩ := hinv
  have hm' := hm
  obtain ⟨hne, hma, hmb, hoa, -, hda, -⟩ := hm'
  have hmw : (L ctx.accounts.pool.data.vault_b).mint ≠ (L ctx.accounts.pool.data.vault_a).mint := by
    rw [hma, hmb]; exact Ne.symm hne
  obtain ⟨a1, b1, -⟩ := leg_into L L1 _ _ _ _ _ _ P _ hin hva hoa hda hU hmw
  have hm1 := vmeta_step L L1 P _ _ _ _ _ _ hin hm
  obtain ⟨-, hma1, hmb1, -, -, -, -⟩ := id hm1
  have hmw1 : (L1 ctx.accounts.pool.data.vault_a).mint ≠ (L1 ctx.accounts.pool.data.vault_b).mint := by
    rw [hma1, hmb1]; exact hne
  obtain ⟨c1, -, c2, -⟩ := leg_out_of L1 L2 _ _ _ _ _ _ _ hT2 hvb hmw1
  have hm2 := vmeta_step L1 L2 P _ _ _ _ _ _ hT2 hm1
  rw [hd]
  refine ⟨hm2, ?_, ?_⟩
  · show ra'.val ≤ (L2 ctx.accounts.pool.data.vault_a).amount + Da
    omega
  · show rb'.val ≤ (L2 ctx.accounts.pool.data.vault_b).amount + Db
    omega

/-- Target 15 on the live `swap_sol_pool`, B→A (as A→B with the sides swapped). -/
theorem swap_btoa_keeps_vaults (ctx ctx' : SwapCtx) (amt mo : U64) (P : Pubkey) (Da Db : Nat)
    (L L1 L2 : Ledger)
    (h : instructions.swap_sol_pool.handler ctx amt .BtoA mo = ok (.Ok (), ctx'))
    (hU : ctx.accounts.user.info.key ≠ P)
    (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
    (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
    (hin : TransferOk L L1 ctx.accounts.user_token_b.info.key ctx.accounts.mint_b.info.key
      ctx.accounts.vault_b.info.key ctx.accounts.user.info.key amt.val)
    (hout : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_a
        ctx.accounts.token_program_a.info ctx.accounts.vault_a.info ctx.accounts.mint_a.info
        ctx.accounts.user_token_a.info ctx.accounts.pool.info a ctx.accounts.mint_a.decimals
        (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts →
      ctx'.accounts.pool.data.reserve_a.val + a.val = ctx.accounts.pool.data.reserve_a.val →
      TransferOk L1 L2 ctx.accounts.vault_a.info.key ctx.accounts.mint_a.info.key
        ctx.accounts.user_token_a.info.key ctx.accounts.pool.info.key a.val)
    (hinv : VaultsOk L P ctx.accounts.pool.data Da Db) :
    VaultsOk L2 P ctx'.accounts.pool.data Da Db := by
  obtain ⟨_e, out, rb', ra', -, -, -, -, -, -, hadd, hsub, hd, -, -, ho1, ho2, -⟩ :=
    swap_ok_inv_btoa ctx ctx' amt mo h
  have e1 := U64.checked_add_some _ _ _ hadd
  obtain ⟨le2, e2⟩ := U64.checked_sub_some _ _ _ hsub
  have hT2 := hout out ⟨ho1, ho2⟩ (by rw [hd]; simp only; omega)
  obtain ⟨hm, hra, hrb⟩ := hinv
  obtain ⟨hne, hma, hmb, -, hob, -, hdb⟩ := id hm
  have hmw : (L ctx.accounts.pool.data.vault_a).mint ≠ (L ctx.accounts.pool.data.vault_b).mint := by
    rw [hma, hmb]; exact hne
  obtain ⟨a1, b1, -⟩ := leg_into L L1 _ _ _ _ _ _ P _ hin hvb hob hdb hU hmw
  have hm1 := vmeta_step L L1 P _ _ _ _ _ _ hin hm
  obtain ⟨-, hma1, hmb1, -, -, -, -⟩ := id hm1
  have hmw1 : (L1 ctx.accounts.pool.data.vault_b).mint ≠ (L1 ctx.accounts.pool.data.vault_a).mint := by
    rw [hma1, hmb1]; exact Ne.symm hne
  obtain ⟨c1, -, c2, -⟩ := leg_out_of L1 L2 _ _ _ _ _ _ _ hT2 hva hmw1
  have hm2 := vmeta_step L1 L2 P _ _ _ _ _ _ hT2 hm1
  rw [hd]
  refine ⟨hm2, ?_, ?_⟩
  · show ra'.val ≤ (L2 ctx.accounts.pool.data.vault_a).amount + Da
    omega
  · show rb'.val ≤ (L2 ctx.accounts.pool.data.vault_b).amount + Db
    omega

/-! ## Remove -/

/-- Target 15 on the live `remove_liquidity_double_sided`: both payouts (vault A → destination A,
    vault B → destination B, signed by the pool PDA) move the ledger as TOK allows; the vaults
    still cover the new reserves. Each leg hypothesis is required only for the call whose amount
    matches what left that reserve. -/
theorem remove_keeps_vaults (ctx ctx' : RemoveCtx) (sh : U16) (P : Pubkey) (Da Db : Nat) (L L1 L2 : Ledger)
    (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx'))
    (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
    (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
    (hla : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_a
        ctx.accounts.token_program_a.info ctx.accounts.vault_a.info ctx.accounts.mint_a.info
        ctx.accounts.destination_a.info ctx.accounts.pool.info a ctx.accounts.mint_a.decimals
        (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts →
      ctx'.accounts.pool.data.reserve_a.val + a.val = ctx.accounts.pool.data.reserve_a.val →
      TransferOk L L1 ctx.accounts.vault_a.info.key ctx.accounts.mint_a.info.key
        ctx.accounts.destination_a.info.key ctx.accounts.pool.info.key a.val)
    (hlb : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_b
        ctx.accounts.token_program_b.info ctx.accounts.vault_b.info ctx.accounts.mint_b.info
        ctx.accounts.destination_b.info ctx.accounts.pool.info a ctx.accounts.mint_b.decimals
        (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
          ctx.accounts.pool.data.bump) ctx.remaining_accounts →
      ctx'.accounts.pool.data.reserve_b.val + a.val = ctx.accounts.pool.data.reserve_b.val →
      TransferOk L1 L2 ctx.accounts.vault_b.info.key ctx.accounts.mint_b.info.key
        ctx.accounts.destination_b.info.key ctx.accounts.pool.info.key a.val)
    (hinv : VaultsOk L P ctx.accounts.pool.data Da Db) :
    VaultsOk L2 P ctx'.accounts.pool.data Da Db := by
  obtain ⟨_ep, _db, _sl, _cfg, _rest, x, y, ra', rb', -, -, -, -, -, -, -, -, -, -, -, -, hsa, hsb,
    hd, la1, la2, lb1, lb2, -⟩ := remove_ok_inv ctx ctx' sh h
  obtain ⟨le1, e1⟩ := U64.checked_sub_some _ _ _ hsa
  obtain ⟨le2, e2⟩ := U64.checked_sub_some _ _ _ hsb
  have hT1 := hla x ⟨la1, la2⟩ (by rw [hd]; simp only; omega)
  have hT2 := hlb y ⟨lb1, lb2⟩ (by rw [hd]; simp only; omega)
  obtain ⟨hm, hra, hrb⟩ := hinv
  obtain ⟨hne, hma, hmb, -, -, -, -⟩ := id hm
  have hmw : (L ctx.accounts.pool.data.vault_b).mint ≠ (L ctx.accounts.pool.data.vault_a).mint := by
    rw [hma, hmb]; exact Ne.symm hne
  obtain ⟨a1, -, b1, -⟩ := leg_out_of L L1 _ _ _ _ _ _ _ hT1 hva hmw
  have hm1 := vmeta_step L L1 P _ _ _ _ _ _ hT1 hm
  obtain ⟨-, hma1, hmb1, -, -, -, -⟩ := id hm1
  have hmw1 : (L1 ctx.accounts.pool.data.vault_a).mint ≠ (L1 ctx.accounts.pool.data.vault_b).mint := by
    rw [hma1, hmb1]; exact hne
  obtain ⟨c1, -, c2, -⟩ := leg_out_of L1 L2 _ _ _ _ _ _ _ hT2 hvb hmw1
  have hm2 := vmeta_step L1 L2 P _ _ _ _ _ _ hT2 hm1
  rw [hd]
  refine ⟨hm2, ?_, ?_⟩
  · show ra'.val ≤ (L2 ctx.accounts.pool.data.vault_a).amount + Da
    omega
  · show rb'.val ≤ (L2 ctx.accounts.pool.data.vault_b).amount + Db
    omega

/-! ## Add -/

/-- Target 15 on the live `add_liquidity_double_sided`: the faction deposit (`faction_amount`)
    and the quote deposit (the computed quote amount), both signed by the arb wallet, move the
    ledger as TOK allows; the vaults still cover the new reserves. Orientation `fia` is the live
    `faction_side_is_a` of the stored mints (one value per pool). -/
theorem add_keeps_vaults (ctx ctx' : AddCtx) (fa mq : U64) (P : Pubkey) (Da Db : Nat) (L L1 L2 : Ledger)
    (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx'))
    (hW : ctx.accounts.wallet.info.key ≠ P)
    (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
    (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
    (hfl : ∀ fia, instructions.add_liquidity_double_sided.faction_side_is_a
        ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b = ok (.Ok fia) →
      TransferOk L L1 ctx.accounts.caller_faction.info.key
        (if fia then ctx.accounts.mint_a.info.key else ctx.accounts.mint_b.info.key)
        (if fia then ctx.accounts.vault_a.info.key else ctx.accounts.vault_b.info.key)
        ctx.accounts.wallet.info.key fa.val)
    (hql : ∀ fia (a : U64), instructions.add_liquidity_double_sided.faction_side_is_a
        ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b = ok (.Ok fia) →
      LegOk (if fia then ctx.accounts.pool.data.token_program_b
          else ctx.accounts.pool.data.token_program_a)
        (if fia then ctx.accounts.token_program_b.info else ctx.accounts.token_program_a.info)
        ctx.accounts.caller_quote.info
        (if fia then ctx.accounts.mint_b.info else ctx.accounts.mint_a.info)
        (if fia then ctx.accounts.vault_b.info else ctx.accounts.vault_a.info)
        ctx.accounts.wallet.info a
        (if fia then ctx.accounts.mint_b.decimals else ctx.accounts.mint_a.decimals)
        (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts →
      (if fia then ctx'.accounts.pool.data.reserve_b.val else ctx'.accounts.pool.data.reserve_a.val)
        = (if fia then ctx.accounts.pool.data.reserve_b.val
            else ctx.accounts.pool.data.reserve_a.val) + a.val →
      TransferOk L1 L2 ctx.accounts.caller_quote.info.key
        (if fia then ctx.accounts.mint_b.info.key else ctx.accounts.mint_a.info.key)
        (if fia then ctx.accounts.vault_b.info.key else ctx.accounts.vault_a.info.key)
        ctx.accounts.wallet.info.key a.val)
    (hinv : VaultsOk L P ctx.accounts.pool.data Da Db) :
    VaultsOk L2 P ctx'.accounts.pool.data Da Db := by
  obtain ⟨_ep, _db, _sl, _cfg, _rest, fia, q, ra', rb', -, -, -, -, -, -, -, -, -, hfs, -, -, -,
    hadds, hd, -, -, ql1, ql2, -⟩ := add_ok_inv ctx ctx' fa mq h
  have hT1 := hfl fia hfs
  obtain ⟨hm, hra, hrb⟩ := hinv
  obtain ⟨hne, hma, hmb, hoa, hob, hda, hdb⟩ := id hm
  cases fia with
  | true =>
    obtain ⟨h1, h2⟩ := hadds
    have e1 := U64.checked_add_some _ _ _ h1; have e2 := U64.checked_add_some _ _ _ h2
    have hT2 := hql true q hfs ⟨ql1, ql2⟩ (by simp only [ite_true]; rw [hd]; simp only; omega)
    simp only [ite_true] at hT1 hT2
    have hmw : (L ctx.accounts.pool.data.vault_b).mint ≠ (L ctx.accounts.pool.data.vault_a).mint := by
      rw [hma, hmb]; exact Ne.symm hne
    obtain ⟨a1, b1, -⟩ := leg_into L L1 _ _ _ _ _ _ P _ hT1 hva hoa hda hW hmw
    have hm1 := vmeta_step L L1 P _ _ _ _ _ _ hT1 hm
    obtain ⟨-, hma1, hmb1, -, hob1, -, hdb1⟩ := id hm1
    have hmw1 : (L1 ctx.accounts.pool.data.vault_a).mint ≠ (L1 ctx.accounts.pool.data.vault_b).mint := by
      rw [hma1, hmb1]; exact hne
    obtain ⟨c1, c2, -⟩ := leg_into L1 L2 _ _ _ _ _ _ P _ hT2 hvb hob1 hdb1 hW hmw1
    have hm2 := vmeta_step L1 L2 P _ _ _ _ _ _ hT2 hm1
    rw [hd]
    refine ⟨hm2, ?_, ?_⟩
    · show ra'.val ≤ (L2 ctx.accounts.pool.data.vault_a).amount + Da
      omega
    · show rb'.val ≤ (L2 ctx.accounts.pool.data.vault_b).amount + Db
      omega
  | false =>
    obtain ⟨h1, h2⟩ := hadds
    have e1 := U64.checked_add_some _ _ _ h1; have e2 := U64.checked_add_some _ _ _ h2
    have hT2 := hql false q hfs ⟨ql1, ql2⟩
      (by simp only [Bool.false_eq_true, ite_false]; rw [hd]; simp only; omega)
    simp only [Bool.false_eq_true, ite_false] at hT1 hT2
    have hmw : (L ctx.accounts.pool.data.vault_a).mint ≠ (L ctx.accounts.pool.data.vault_b).mint := by
      rw [hma, hmb]; exact hne
    obtain ⟨a1, b1, -⟩ := leg_into L L1 _ _ _ _ _ _ P _ hT1 hvb hob hdb hW hmw
    have hm1 := vmeta_step L L1 P _ _ _ _ _ _ hT1 hm
    obtain ⟨-, hma1, hmb1, hoa1, -, hda1, -⟩ := id hm1
    have hmw1 : (L1 ctx.accounts.pool.data.vault_b).mint ≠ (L1 ctx.accounts.pool.data.vault_a).mint := by
      rw [hma1, hmb1]; exact Ne.symm hne
    obtain ⟨c1, c2, -⟩ := leg_into L1 L2 _ _ _ _ _ _ P _ hT2 hva hoa1 hda1 hW hmw1
    have hm2 := vmeta_step L1 L2 P _ _ _ _ _ _ hT2 hm1
    rw [hd]
    refine ⟨hm2, ?_, ?_⟩
    · show ra'.val ≤ (L2 ctx.accounts.pool.data.vault_a).amount + Da
      omega
    · show rb'.val ≤ (L2 ctx.accounts.pool.data.vault_b).amount + Db
      omega

/-! ## Init (the base case) -/

/-- Target 15 on the live `initialize_pool`: starting from the two vaults Anchor just created
    (INIT-VAULT: empty, on mint a / mint b, owned by the pool PDA `P`, no delegate), the admin's
    two seed deposits (amounts `a` and `b`) move the ledger as TOK allows; then the vaults cover
    the stored reserves (equal to them, in fact). -/
theorem init_vaults (ctx ctx' : InitCtx) (fee : U16) (a b : U64) (P : Pubkey) (L0 L1 L2 : Ledger)
    (h : instructions.initialize_pool.handler ctx fee a b = ok (.Ok (), ctx'))
    (hA : ctx.accounts.admin.info.key ≠ P)
    (hva : L0 ctx.accounts.vault_a.info.key = ⟨ctx.accounts.mint_a.info.key, P, none, 0⟩)
    (hvb : L0 ctx.accounts.vault_b.info.key = ⟨ctx.accounts.mint_b.info.key, P, none, 0⟩)
    (hla : TransferOk L0 L1 ctx.accounts.source_a.info.key ctx.accounts.mint_a.info.key
      ctx.accounts.vault_a.info.key ctx.accounts.admin.info.key a.val)
    (hlb : TransferOk L1 L2 ctx.accounts.source_b.info.key ctx.accounts.mint_b.info.key
      ctx.accounts.vault_b.info.key ctx.accounts.admin.info.key b.val) :
    VaultsOk L2 P ctx'.accounts.pool.data 0 0 ∧
    (L2 ctx'.accounts.pool.data.vault_a).amount = ctx'.accounts.pool.data.reserve_a.val ∧
    (L2 ctx'.accounts.pool.data.vault_b).amount = ctx'.accounts.pool.data.reserve_b.val := by
  obtain ⟨_pt, -, hne, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := init_ok_inv ctx ctx' fee a b h
  have hm0 : VMeta L0 P ctx'.accounts.pool.data := by
    rw [hd]; simp only [VMeta]; rw [hva, hvb]; exact ⟨hne, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmw : (L0 ctx.accounts.vault_b.info.key).mint ≠ (L0 ctx.accounts.vault_a.info.key).mint := by
    rw [hva, hvb]; exact Ne.symm hne
  obtain ⟨a1, b1, -⟩ := leg_into L0 L1 _ _ _ _ _ _ P _ hla rfl (by rw [hva]) (by rw [hva]) hA hmw
  have hm1 := vmeta_step L0 L1 P _ _ _ _ _ _ hla hm0
  have hm1' := hm1
  rw [hd] at hm1'
  obtain ⟨-, hma1, hmb1, -, hob1, -, hdb1⟩ := hm1'
  have hmw1 : (L1 ctx.accounts.vault_a.info.key).mint ≠ (L1 ctx.accounts.vault_b.info.key).mint := by
    simp only at hma1 hmb1; rw [hma1, hmb1]; exact hne
  obtain ⟨c1, c2, -⟩ := leg_into L1 L2 _ _ _ _ _ _ P _ hlb rfl hob1 hdb1 hA hmw1
  have hm2 := vmeta_step L1 L2 P _ _ _ _ _ _ hlb hm1
  rw [hva] at a1; rw [hvb] at b1
  simp only at a1 b1
  refine ⟨⟨hm2, ?_, ?_⟩, ?_, ?_⟩ <;> rw [hd] <;> simp only <;> omega

/-! ## Any run -/

/-- Assumption EXT for one pool record `d`: a step outside this pool's AMM instructions keeps
    both vaults' mint, owner and delegate, and never lowers their balances. -/
def ExtStep (L L' : Ledger) (d : state.pool.PoolState) : Prop :=
  ∀ V, (V = d.vault_a ∨ V = d.vault_b) →
    (L' V).mint = (L V).mint ∧ (L' V).owner = (L V).owner ∧ (L' V).delegate = (L V).delegate ∧
    (L V).amount ≤ (L' V).amount

structure World where
  L : Ledger
  pool : state.pool.PoolState

/-- The steps the proof covers: each AMM step is a successful live handler run on the current
    pool, with the ledger moved as TOK allows for the calls that handler made. -/
inductive Step (P : Pubkey) : World → World → Prop
  | swapAtoB (ctx ctx' : SwapCtx) (amt mo : U64) (L1 L2 : Ledger) (w : World)
      (hpool : ctx.accounts.pool.data = w.pool)
      (h : instructions.swap_sol_pool.handler ctx amt .AtoB mo = ok (.Ok (), ctx'))
      (hU : ctx.accounts.user.info.key ≠ P)
      (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
      (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
      (hin : TransferOk w.L L1 ctx.accounts.user_token_a.info.key ctx.accounts.mint_a.info.key
        ctx.accounts.vault_a.info.key ctx.accounts.user.info.key amt.val)
      (hout : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_b
          ctx.accounts.token_program_b.info ctx.accounts.vault_b.info ctx.accounts.mint_b.info
          ctx.accounts.user_token_b.info ctx.accounts.pool.info a ctx.accounts.mint_b.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
            ctx.accounts.pool.data.bump) ctx.remaining_accounts →
        ctx'.accounts.pool.data.reserve_b.val + a.val = ctx.accounts.pool.data.reserve_b.val →
        TransferOk L1 L2 ctx.accounts.vault_b.info.key ctx.accounts.mint_b.info.key
          ctx.accounts.user_token_b.info.key ctx.accounts.pool.info.key a.val) :
      Step P w ⟨L2, ctx'.accounts.pool.data⟩
  | swapBtoA (ctx ctx' : SwapCtx) (amt mo : U64) (L1 L2 : Ledger) (w : World)
      (hpool : ctx.accounts.pool.data = w.pool)
      (h : instructions.swap_sol_pool.handler ctx amt .BtoA mo = ok (.Ok (), ctx'))
      (hU : ctx.accounts.user.info.key ≠ P)
      (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
      (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
      (hin : TransferOk w.L L1 ctx.accounts.user_token_b.info.key ctx.accounts.mint_b.info.key
        ctx.accounts.vault_b.info.key ctx.accounts.user.info.key amt.val)
      (hout : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_a
          ctx.accounts.token_program_a.info ctx.accounts.vault_a.info ctx.accounts.mint_a.info
          ctx.accounts.user_token_a.info ctx.accounts.pool.info a ctx.accounts.mint_a.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
            ctx.accounts.pool.data.bump) ctx.remaining_accounts →
        ctx'.accounts.pool.data.reserve_a.val + a.val = ctx.accounts.pool.data.reserve_a.val →
        TransferOk L1 L2 ctx.accounts.vault_a.info.key ctx.accounts.mint_a.info.key
          ctx.accounts.user_token_a.info.key ctx.accounts.pool.info.key a.val) :
      Step P w ⟨L2, ctx'.accounts.pool.data⟩
  | add (ctx ctx' : AddCtx) (fa mq : U64) (L1 L2 : Ledger) (w : World)
      (hpool : ctx.accounts.pool.data = w.pool)
      (h : instructions.add_liquidity_double_sided.handler ctx fa mq = ok (.Ok (), ctx'))
      (hW : ctx.accounts.wallet.info.key ≠ P)
      (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
      (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
      (hfl : ∀ fia, instructions.add_liquidity_double_sided.faction_side_is_a
          ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b = ok (.Ok fia) →
        TransferOk w.L L1 ctx.accounts.caller_faction.info.key
          (if fia then ctx.accounts.mint_a.info.key else ctx.accounts.mint_b.info.key)
          (if fia then ctx.accounts.vault_a.info.key else ctx.accounts.vault_b.info.key)
          ctx.accounts.wallet.info.key fa.val)
      (hql : ∀ fia (a : U64), instructions.add_liquidity_double_sided.faction_side_is_a
          ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b = ok (.Ok fia) →
        LegOk (if fia then ctx.accounts.pool.data.token_program_b
            else ctx.accounts.pool.data.token_program_a)
          (if fia then ctx.accounts.token_program_b.info else ctx.accounts.token_program_a.info)
          ctx.accounts.caller_quote.info
          (if fia then ctx.accounts.mint_b.info else ctx.accounts.mint_a.info)
          (if fia then ctx.accounts.vault_b.info else ctx.accounts.vault_a.info)
          ctx.accounts.wallet.info a
          (if fia then ctx.accounts.mint_b.decimals else ctx.accounts.mint_a.decimals)
          (Std.Array.empty (Slice (Slice U8))).to_slice ctx.remaining_accounts →
        (if fia then ctx'.accounts.pool.data.reserve_b.val
          else ctx'.accounts.pool.data.reserve_a.val)
          = (if fia then ctx.accounts.pool.data.reserve_b.val
              else ctx.accounts.pool.data.reserve_a.val) + a.val →
        TransferOk L1 L2 ctx.accounts.caller_quote.info.key
          (if fia then ctx.accounts.mint_b.info.key else ctx.accounts.mint_a.info.key)
          (if fia then ctx.accounts.vault_b.info.key else ctx.accounts.vault_a.info.key)
          ctx.accounts.wallet.info.key a.val) :
      Step P w ⟨L2, ctx'.accounts.pool.data⟩
  | remove (ctx ctx' : RemoveCtx) (sh : U16) (L1 L2 : Ledger) (w : World)
      (hpool : ctx.accounts.pool.data = w.pool)
      (h : instructions.remove_liquidity_double_sided.handler ctx sh = ok (.Ok (), ctx'))
      (hva : ctx.accounts.vault_a.info.key = ctx.accounts.pool.data.vault_a)
      (hvb : ctx.accounts.vault_b.info.key = ctx.accounts.pool.data.vault_b)
      (hla : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_a
          ctx.accounts.token_program_a.info ctx.accounts.vault_a.info ctx.accounts.mint_a.info
          ctx.accounts.destination_a.info ctx.accounts.pool.info a ctx.accounts.mint_a.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
            ctx.accounts.pool.data.bump) ctx.remaining_accounts →
        ctx'.accounts.pool.data.reserve_a.val + a.val = ctx.accounts.pool.data.reserve_a.val →
        TransferOk w.L L1 ctx.accounts.vault_a.info.key ctx.accounts.mint_a.info.key
          ctx.accounts.destination_a.info.key ctx.accounts.pool.info.key a.val)
      (hlb : ∀ a : U64, LegOk ctx.accounts.pool.data.token_program_b
          ctx.accounts.token_program_b.info ctx.accounts.vault_b.info ctx.accounts.mint_b.info
          ctx.accounts.destination_b.info ctx.accounts.pool.info a ctx.accounts.mint_b.decimals
          (poolSeeds ctx.accounts.pool.data.mint_a ctx.accounts.pool.data.mint_b
            ctx.accounts.pool.data.bump) ctx.remaining_accounts →
        ctx'.accounts.pool.data.reserve_b.val + a.val = ctx.accounts.pool.data.reserve_b.val →
        TransferOk L1 L2 ctx.accounts.vault_b.info.key ctx.accounts.mint_b.info.key
          ctx.accounts.destination_b.info.key ctx.accounts.pool.info.key a.val) :
      Step P w ⟨L2, ctx'.accounts.pool.data⟩
  | other (L' : Ledger) (w : World) (hE : ExtStep w.L L' w.pool) : Step P w ⟨L', w.pool⟩

theorem ext_keeps_vaults (L L' : Ledger) (P : Pubkey) (d : state.pool.PoolState) (Da Db : Nat)
    (hE : ExtStep L L' d) (hinv : VaultsOk L P d Da Db) : VaultsOk L' P d Da Db := by
  obtain ⟨⟨hne, hma, hmb, hoa, hob, hda, hdb⟩, hra, hrb⟩ := hinv
  obtain ⟨ma, oa, da, aa⟩ := hE d.vault_a (Or.inl rfl)
  obtain ⟨mb, ob, db, ab⟩ := hE d.vault_b (Or.inr rfl)
  exact ⟨⟨hne, ma.trans hma, mb.trans hmb, oa.trans hoa, ob.trans hob, da.trans hda, db.trans hdb⟩,
    by omega, by omega⟩

/-- **Target 15 (any run).** From any world where the pool's vaults cover its reserves (true right
    after `initialize_pool`: `init_vaults`), after ANY sequence of successful swaps (either way),
    adds, removes and outside steps, each vault still holds at least its stored reserve.
    Assumptions: TOK, EXT (no issuer action), and the Anchor account checks listed in the header. -/
theorem vaults_cover_reserves (P : Pubkey) (Da Db : Nat) (w w' : World)
    (hrun : Relation.ReflTransGen (Step P) w w') (h0 : VaultsOk w.L P w.pool Da Db) :
    VaultsOk w'.L P w'.pool Da Db := by
  induction hrun with
  | refl => exact h0
  | tail _ hs ih =>
    cases hs with
    | swapAtoB ctx ctx' amt mo L1 L2 w hpool h hU hva hvb hin hout =>
      rw [← hpool] at ih
      exact swap_atob_keeps_vaults ctx ctx' amt mo P Da Db _ L1 L2 h hU hva hvb hin hout ih
    | swapBtoA ctx ctx' amt mo L1 L2 w hpool h hU hva hvb hin hout =>
      rw [← hpool] at ih
      exact swap_btoa_keeps_vaults ctx ctx' amt mo P Da Db _ L1 L2 h hU hva hvb hin hout ih
    | add ctx ctx' fa mq L1 L2 w hpool h hW hva hvb hfl hql =>
      rw [← hpool] at ih
      exact add_keeps_vaults ctx ctx' fa mq P Da Db _ L1 L2 h hW hva hvb hfl hql ih
    | remove ctx ctx' sh L1 L2 w hpool h hva hvb hla hlb =>
      rw [← hpool] at ih
      exact remove_keeps_vaults ctx ctx' sh P Da Db _ L1 L2 h hva hvb hla hlb ih
    | other L' w hE => exact ext_keeps_vaults _ _ P _ Da Db hE ih

/-- **Target 15, from creation.** A pool created by a successful `initialize_pool` (with the
    seed deposits as TOK allows, INIT-VAULT) is backed after every later covered step. -/
theorem pool_always_backed (ctx ctx' : InitCtx) (fee : U16) (a b : U64) (P : Pubkey)
    (L0 L1 L2 : Ledger)
    (h : instructions.initialize_pool.handler ctx fee a b = ok (.Ok (), ctx'))
    (hA : ctx.accounts.admin.info.key ≠ P)
    (hva : L0 ctx.accounts.vault_a.info.key = ⟨ctx.accounts.mint_a.info.key, P, none, 0⟩)
    (hvb : L0 ctx.accounts.vault_b.info.key = ⟨ctx.accounts.mint_b.info.key, P, none, 0⟩)
    (hla : TransferOk L0 L1 ctx.accounts.source_a.info.key ctx.accounts.mint_a.info.key
      ctx.accounts.vault_a.info.key ctx.accounts.admin.info.key a.val)
    (hlb : TransferOk L1 L2 ctx.accounts.source_b.info.key ctx.accounts.mint_b.info.key
      ctx.accounts.vault_b.info.key ctx.accounts.admin.info.key b.val)
    (w' : World) (hrun : Relation.ReflTransGen (Step P) ⟨L2, ctx'.accounts.pool.data⟩ w') :
    w'.pool.reserve_a.val ≤ (w'.L w'.pool.vault_a).amount ∧
    w'.pool.reserve_b.val ≤ (w'.L w'.pool.vault_b).amount := by
  have := (vaults_cover_reserves P 0 0 _ w' hrun
    (init_vaults ctx ctx' fee a b P L0 L1 L2 h hA hva hvb hla hlb).1).2
  simpa using this

end FffProofs.Amm.Vault
