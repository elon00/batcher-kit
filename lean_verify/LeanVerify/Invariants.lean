import LeanVerify.Transitions
namespace LeanVerify
def batcher_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= batcher_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
