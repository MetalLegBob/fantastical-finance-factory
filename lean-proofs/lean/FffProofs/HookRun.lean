/- Targets 91 and 92 over any run.

   91: a world is the whitelist authority, the set of whitelisted addresses, and whether the
   authority account exists. Its steps are the live admin handlers (each through its inversion
   theorem in HookAdmin.lean), and "nothing changes" for everything else: the live hook handler
   changes no account (`hook_ok_iff`), `initialize_extra_account_meta_list` writes only the
   extra-account-meta PDA, and no other program can write an account the hook program owns.

   92: balances under hooked transfers, in the same run world as 91 (see the section below and
   its named assumption WLSYNC). Assumption HOOKALL: every transfer of the three mints is a
   Token-2022 `transfer_checked`, which calls the hook with the transfer's real source and
   destination (the mints' TransferHook extension points at the hook program, read 2026-12-14)
   and moves `x` from source to destination (T22). Named bypasses, which this theorem does NOT
   cover: (1) Token-2022 `Burn`/`BurnChecked` lower a holder's balance with no hook call and no
   counterparty; (2) Token-2022 `SetAuthority(AccountOwner)` hands a whole token account (and
   its balance) to a new owner without a transfer, on any account without the ImmutableOwner
   extension (ATAs have it; other token accounts need not); (3) the whitelist itself can still
   grow, because the authority is `Some(GDY4Qu3…)` (the Squads vault), not burned. -/
import FffProofs.HookAdmin
open Aeneas Aeneas.Std Result fff_hook
namespace FffProofs.Hook

/-- The hook program's admin state. -/
structure HW where
  auth : Option Pubkey
  wl : Set Pubkey
  init : Bool

/-- One step of the world: a successful live admin handler, or anything else (no change). -/
def HStep (w w' : HW) : Prop :=
  (∃ ctx ctx', instructions.add_whitelist_entry.handler ctx = ok (.Ok (), ctx') ∧
    w.auth = ctx.accounts.whitelist_authority.data.authority ∧
    w'.auth = ctx'.accounts.whitelist_authority.data.authority ∧
    w'.wl = insert ctx'.accounts.whitelist_entry.data.address w.wl ∧ w'.init = w.init) ∨
  (∃ ctx ctx', instructions.burn_authority.handler ctx = ok (.Ok (), ctx') ∧
    w.auth = ctx.accounts.whitelist_authority.data.authority ∧
    w'.auth = ctx'.accounts.whitelist_authority.data.authority ∧ w'.wl = w.wl ∧ w'.init = w.init) ∨
  (∃ ctx ctx' n, instructions.transfer_authority.handler ctx n = ok (.Ok (), ctx') ∧
    w.auth = ctx.accounts.whitelist_authority.data.authority ∧
    w'.auth = ctx'.accounts.whitelist_authority.data.authority ∧ w'.wl = w.wl ∧ w'.init = w.init) ∨
  -- INIT: Anchor `init` lets `initialize_authority` run only while the account does not exist
  (∃ ctx ctx', instructions.initialize_authority.handler ctx = ok (.Ok (), ctx') ∧ w.init = false ∧
    w'.auth = ctx'.accounts.whitelist_authority.data.authority ∧ w'.wl = w.wl ∧ w'.init = true) ∨
  w' = w

/-- Target 91 over any run: once the authority account exists, the whitelist only grows, and a
    burned (`none`) authority stays burned. -/
theorem hook_admin_forever (w w' : HW) (hrun : Relation.ReflTransGen HStep w w')
    (hi : w.init = true) :
    w.wl ⊆ w'.wl ∧ (w.auth = none → w'.auth = none) ∧ w'.init = true := by
  induction hrun with
  | refl => exact ⟨subset_rfl, id, hi⟩
  | tail _ hst ih =>
    obtain ⟨hsub, hnone, hini⟩ := ih
    rename_i b c _
    rcases hst with ⟨ctx, ctx', h, ha, ha', hw, hn⟩ | ⟨ctx, ctx', h, ha, ha', hw, hn⟩ |
      ⟨ctx, ctx', n, h, ha, ha', hw, hn⟩ | ⟨ctx, ctx', h, hn0, ha', hw, hn⟩ | rfl
    · obtain ⟨hauth, -, -, hwa⟩ := add_ok_inv ctx ctx' h
      refine ⟨hw ▸ hsub.trans (Set.subset_insert _ _), fun h0 => ?_, hn ▸ hini⟩
      have := hnone h0; rw [ha, hauth] at this; cases this
    · obtain ⟨hwa, -⟩ := burn_ok_inv ctx ctx' h
      refine ⟨hw ▸ hsub, fun _ => by rw [ha', hwa], hn ▸ hini⟩
    · obtain ⟨hauth, -, -⟩ := xfer_ok_inv ctx ctx' n h
      refine ⟨hw ▸ hsub, fun h0 => ?_, hn ▸ hini⟩
      have := hnone h0; rw [ha, hauth] at this; cases this
    · rw [hini] at hn0; cases hn0
    · exact ⟨hsub, hnone, hini⟩

/-! ## Target 92

The run world pairs the target-91 admin state (`HW`, whose `wl` is the set of whitelisted token
accounts) with the balances of one mint. A step is either an admin step (`HStep`, balances
unchanged) or one hooked transfer (`TStep`). The conclusion is about the step's OWN source and
destination and the run's own whitelist at that step.

Named assumption WLSYNC (a conjunct of `TStep`): the whitelist PDAs the hook reads reflect the
run's whitelist, i.e. if the hook's source (destination) whitelist account checks out (`WL`) then
the source (destination) token account is in `w.adm.wl`. Why it holds on chain: a whitelist PDA
for `t` is owned by the hook program, is non-empty only after `add_whitelist_entry` created it
with Anchor `init` on seeds `[b"whitelist", t]` (the step that inserts `t` into `wl` in `HStep`;
`add_ok_inv`), and no instruction closes it; entries that existed before the run's first state
must be in that state's `wl`. `data_is_empty` and `find_program_address` are opaque, so this
link cannot be derived inside the model; it is stated per step instead. -/

/-- T22 on balances: `x` moves from `src` to `dst` and nothing else changes. -/
def Moved (A A' : Pubkey → Nat) (src dst : Pubkey) (x : Nat) : Prop :=
  if src = dst then A' = A
  else A' src + x = A src ∧ A' dst = A dst + x ∧ ∀ k, k ≠ src → k ≠ dst → A' k = A k

/-- The run world: the hook's admin state and the balances of one hooked mint. -/
structure RW where
  adm : HW
  bal : Pubkey → Nat

/-- One hooked transfer (HOOKALL) with transfer context `ctx`: the live hook accepted it, the
    source-side lookup returns (`htot`), WLSYNC links the hook's whitelist accounts to the run's
    whitelist, the admin state is unchanged, and Token-2022 moves `x` from the step's own source
    to its own destination (T22). -/
def TStep (w w' : RW) (ctx : HookCtx) (x : U64) : Prop :=
  instructions.transfer_hook.handler ctx x = ok (.Ok (), ctx) ∧
  (∃ b, instructions.transfer_hook.is_whitelisted ctx.accounts.whitelist_source.info
    ctx.accounts.source_token.info.key = ok b) ∧
  (WL ctx.accounts.whitelist_source.info ctx.accounts.source_token.info.key →
    ctx.accounts.source_token.info.key ∈ w.adm.wl) ∧
  (WL ctx.accounts.whitelist_destination.info ctx.accounts.destination_token.info.key →
    ctx.accounts.destination_token.info.key ∈ w.adm.wl) ∧
  w'.adm = w.adm ∧
  Moved w.bal w'.bal ctx.accounts.source_token.info.key ctx.accounts.destination_token.info.key x.val

/-- One step of the run world: a target-91 admin step (balances unchanged) or a hooked transfer. -/
def RStep (w w' : RW) : Prop :=
  (HStep w.adm w'.adm ∧ w'.bal = w.bal) ∨ ∃ ctx x, TStep w w' ctx x

theorem rstep_adm {w w' : RW} (h : RStep w w') : HStep w.adm w'.adm := by
  rcases h with ⟨h, -⟩ | ⟨ctx, x, -, -, -, -, ha, -⟩
  · exact h
  · rw [ha]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem run_adm {w w' : RW} (h : Relation.ReflTransGen RStep w w') :
    Relation.ReflTransGen HStep w.adm w'.adm := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (rstep_adm hs)

/-- Target 92, one step: if a hooked transfer changes the balance of an account `k` that is not
    in the run's whitelist, then `k` is that transfer's own source and its destination is in the
    whitelist, or `k` is its own destination and its source is in the whitelist. -/
theorem tstep_counterparty (w w' : RW) (ctx : HookCtx) (x : U64) (h : TStep w w' ctx x)
    (k : Pubkey) (hk : k ∉ w.adm.wl) (hch : w'.bal k ≠ w.bal k) :
    (k = ctx.accounts.source_token.info.key ∧ ctx.accounts.destination_token.info.key ∈ w.adm.wl) ∨
    (k = ctx.accounts.destination_token.info.key ∧ ctx.accounts.source_token.info.key ∈ w.adm.wl) := by
  obtain ⟨hh, htot, hss, hsd, -, hm⟩ := h
  obtain ⟨-, -, -, hw, -⟩ := (hook_ok_iff_wl ctx ctx x htot).1 hh
  have hw' : ctx.accounts.source_token.info.key ∈ w.adm.wl ∨
      ctx.accounts.destination_token.info.key ∈ w.adm.wl := hw.imp hss hsd
  unfold Moved at hm
  split_ifs at hm with heq
  · rw [hm] at hch; exact absurd rfl hch
  obtain ⟨-, -, hrest⟩ := hm
  by_cases hks : k = ctx.accounts.source_token.info.key
  · subst hks; rcases hw' with h | h
    · exact absurd h hk
    · exact Or.inl ⟨rfl, h⟩
  by_cases hkd : k = ctx.accounts.destination_token.info.key
  · subst hkd; rcases hw' with h | h
    · exact Or.inr ⟨rfl, h⟩
    · exact absurd h hk
  exact absurd (hrest k hks hkd) hch

/-- Target 92 over any run (admin steps and hooked transfers interleaved), from an initialised
    hook: if account `k` is not whitelisted at the end of the run and its balance differs between
    the start and the end, then some hooked transfer in the run changed `k`'s balance, `k` was not
    whitelisted then (whitelists only grow, target 91), and that same transfer's other side (its
    own destination if `k` was the source, its own source if `k` was the destination) was in the
    run's whitelist at that step. -/
theorem run_counterparty (w0 wn : RW) (hrun : Relation.ReflTransGen RStep w0 wn)
    (hi : w0.adm.init = true) (k : Pubkey) (hk : k ∉ wn.adm.wl) (hch : wn.bal k ≠ w0.bal k) :
    ∃ w w' ctx x, Relation.ReflTransGen RStep w0 w ∧ TStep w w' ctx x ∧
      Relation.ReflTransGen RStep w' wn ∧ w'.bal k ≠ w.bal k ∧ k ∉ w.adm.wl ∧
      ((k = ctx.accounts.source_token.info.key ∧ ctx.accounts.destination_token.info.key ∈ w.adm.wl) ∨
       (k = ctx.accounts.destination_token.info.key ∧ ctx.accounts.source_token.info.key ∈ w.adm.wl)) := by
  revert hk hch
  induction hrun with
  | refl => intro _ hch; exact absurd rfl hch
  | tail hab hbc ih =>
    rename_i b c
    intro hk hch
    have hib : b.adm.init = true := (hook_admin_forever _ _ (run_adm hab) hi).2.2
    have hkb : k ∉ b.adm.wl := fun hm =>
      hk ((hook_admin_forever _ _ (Relation.ReflTransGen.single (rstep_adm hbc)) hib).1 hm)
    by_cases hbk : c.bal k = b.bal k
    · obtain ⟨w, w', ctx, x, h0, hst, h1, rest⟩ := ih hkb (by rw [← hbk]; exact hch)
      exact ⟨w, w', ctx, x, h0, hst, h1.tail hbc, rest⟩
    · rcases hbc with ⟨-, hb⟩ | ⟨ctx, x, hst⟩
      · exact absurd (by rw [hb]) hbk
      · exact ⟨b, c, ctx, x, hab, hst, Relation.ReflTransGen.refl, hbk, hkb,
          tstep_counterparty b c ctx x hst k hkb hbk⟩

end FffProofs.Hook
