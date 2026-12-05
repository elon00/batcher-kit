import LeanVerify.Invariants
namespace LeanVerify
theorem batcher_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : batcher_kitMint st amt val = none := by
  simp [batcher_kitMint, hLock]

theorem batcher_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * batcher_kitUnitCostWei) : batcher_kitMint st amt val = none := by
  unfold batcher_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem batcher_kit_zero_owner_rejected (st : ContractState) :
    batcher_kitAcceptOwner st 0 = none := by
  simp [batcher_kitAcceptOwner]
end LeanVerify
