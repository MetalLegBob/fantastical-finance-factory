/- Target 100 (batch layout), part 4: Vote's raw read of Staking's `UserStake`.

   `cast_vote` does not deserialise `UserStake`; it checks the 8-byte discriminator, compares bytes
   8..40 with the voter's key, and reads the weight from bytes 40..48
   (vote-program/src/constants.rs:109-129, `USER_STAKE_STAKED_BALANCE_OFFSET = 40`;
   instructions/cast_vote.rs:126-145). `StakeRead` (VoteHandlers.lean) is exactly what the live,
   machine-translated handler checks (`cast_ok_inv`). The owner's layout is the Borsh encoding of
   Staking's translated `UserStake` (staking/src/state/user_stake.rs). -/
import FffProofs.LayoutBytes
import FffProofs.VoteHandlers
import FffStaking.Types
open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace FffProofs.Layout

/-- Owner: Staking `UserStake`. -/
def encUserStake (s : fff_staking.state.user_stake.UserStake) : Bytes :=
    eArr s.owner ++
    eU64 s.staked_balance ++
    eU128 s.rewards_per_token_paid ++
    eU64 s.rewards_earned ++
    eU64 s.total_claimed ++
    eU64 s.first_stake_slot ++
    eU64 s.last_update_slot ++
    eI64 s.last_claim_ts ++
    eU8 s.bump

/-- The data is 97 bytes; with the discriminator 105 (Rust: `UserStake::LEN == 105`, tested). -/
theorem user_stake_len (s : fff_staking.state.user_stake.UserStake) :
    (encUserStake s).length = 97 := by
  unfold encUserStake; layout_len

/-- Vote's offset 40 is the owner's: 8 (discriminator) + 32 (`owner`). -/
theorem staked_balance_offset (s : fff_staking.state.user_stake.UserStake) :
    fff_vote.constants.USER_STAKE_STAKED_BALANCE_OFFSET.val = 8 + (eArr s.owner).length := by
  unfold fff_vote.constants.USER_STAKE_STAKED_BALANCE_OFFSET; simp

/-- **Vote reads the owner's stake.** If the user-stake account holds 8 bytes followed by the Borsh
    bytes of a `UserStake` `s`, then whatever passes Vote's raw check (`StakeRead`, what the live
    `cast_vote` accepts) has: the 8 bytes are Vote's `USER_STAKE_DISCRIMINATOR`, the key it matched
    is `s.owner`, and the weight it read is `s.staked_balance`. -/
theorem stake_read_owner (s : fff_staking.state.user_stake.UserStake) (data : alloc.vec.Vec U8)
    (d : Bytes) (hd : d.length = 8) (hdata : data.slice.val = d ++ encUserStake s)
    (key : fff_vote.anchor_lang.Pubkey) (weight : U64) (h : FffProofs.Vote.StakeRead data key weight) :
    d = fff_vote.constants.USER_STAKE_DISCRIMINATOR.val ∧ key = s.owner ∧
      weight = s.staked_balance := by
  obtain ⟨_, hdisc, hkey, a, hw, ha⟩ := h
  rw [hdata] at hdisc hkey ha
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdisc]; simp [hd]
  · apply arr_ext; rw [← hkey]; simp [encUserStake, List.drop_append, hd, eArr]
  · rw [hw]; apply u64_read; rw [ha]; simp [encUserStake, List.drop_append, hd]

/-- And the converse: the owner's bytes behind Vote's discriminator PASS Vote's check, for the
    owner's key, with the owner's balance as the weight. -/
theorem stake_read_of_owner (s : fff_staking.state.user_stake.UserStake) (data : alloc.vec.Vec U8)
    (hdata : data.slice.val = fff_vote.constants.USER_STAKE_DISCRIMINATOR.val ++ encUserStake s) :
    FffProofs.Vote.StakeRead data s.owner s.staked_balance := by
  have hd : fff_vote.constants.USER_STAKE_DISCRIMINATOR.val.length = 8 := by simp
  refine ⟨?_, ?_, ?_, core.num.U64.to_le_bytes s.staked_balance, (u64_le_roundtrip _).symm, ?_⟩
  · rw [hdata]; simp [encUserStake, hd]
  · rw [hdata]; simp [hd]
  · rw [hdata]; simp [encUserStake, List.drop_append, hd, eArr]
  · rw [hdata]; simp [encUserStake, List.drop_append, hd, eU64]

/-- **Handler level.** A successful live `cast_vote` on a user-stake account holding a Staking
    `UserStake` `s` (behind any 8 bytes) records the voter as `s.owner` and the weight as exactly
    `s.staked_balance`, in the receipt and in the tally (`CastAdd`). -/
theorem cast_weight_is_staked_balance (ctx ctx' : FffProofs.Vote.CastCtx) (week : U64) (choice : U8)
    (rc : core.result.Result fff_vote.anchor_lang.Clock fff_vote.anchor_lang.error.Error)
    (hclk : fff_vote.anchor_lang.Clock.get = ok rc)
    (h : fff_vote.instructions.cast_vote.handler ctx week choice = ok (.Ok (), ctx'))
    (s : fff_staking.state.user_stake.UserStake) (d : Bytes) (hd : d.length = 8)
    (hdata : ctx.accounts.user_stake.data.slice.val = d ++ encUserStake s) :
    ctx.accounts.voter.info.key = s.owner ∧
      ctx'.accounts.receipt.data = fff_vote.state.Receipt.mk s.owner week choice s.staked_balance
        ctx.bumps.receipt ∧
      ∃ wb wl, FffProofs.Vote.CastAdd choice ctx.accounts.tally.data s.staked_balance wb wl ∧
        ctx'.accounts.tally.data =
          fff_vote.state.Tally.mk week wb wl ctx.bumps.tally ctx.accounts.tally.data.reserved := by
  obtain ⟨c, weight, wb, wl, _, _, hsr, _, hadd, htally, hrec, _⟩ :=
    FffProofs.Vote.cast_ok_inv ctx ctx' week choice rc hclk h
  obtain ⟨_, hkey, hw⟩ := stake_read_owner s _ d hd hdata _ _ hsr
  subst hw
  exact ⟨hkey, by rw [hrec, hkey], wb, wl, hadd, htally⟩

end FffProofs.Layout
