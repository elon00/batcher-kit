import LeanVerify.Correctness
namespace LeanVerify
def batcher_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (batcher_kitMint batcher_kitInit 2 (2 * batcher_kitUnitCostWei)).isSome = true := by decide
example : batcher_kitMint { batcher_kitInit with locked := 2 } 1 batcher_kitUnitCostWei = none := by decide
example : batcher_kitAcceptOwner batcher_kitInit 0 = none := by decide
end LeanVerify
