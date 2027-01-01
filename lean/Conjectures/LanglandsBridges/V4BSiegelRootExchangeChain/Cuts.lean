import Conjectures.LanglandsBridges.V4BSiegelRootExchangeChain.Reg
namespace BR

def cut (m i j : ℕ) : Masks m :=
  ({p | p.1 < p.2 ∧ (p.1.val + p.2.val < m ∨ p.1.val < i ∨ (p.1.val = i ∧ p.2.val < j))},
   {p | p.1 < p.2 ∧ m < p.1.val + p.2.val ∧ (i+1 < p.1.val ∨ (p.1.val = i+1 ∧ j ≤ p.2.val))})

set_option maxHeartbeats 400000 in
theorem cutReg (m i j : ℕ) : Reg (cut m i j) := by
  constructor
  · intro a b c d h h1 h2 h3
    simp only [Pos,cut,Set.mem_setOf_eq] at h ⊢
    rcases h with h|h <;> omega
  · intro a b c d h h1 h2 h3
    simp only [Neg,cut,Set.mem_setOf_eq] at h ⊢
    rcases h with h|h <;> omega
  · intro a b c d h g hcb
    simp only [Pos,Neg,cut,Set.mem_setOf_eq] at h g
    rcases h with h|h <;> rcases g with g|g <;> omega
end BR
