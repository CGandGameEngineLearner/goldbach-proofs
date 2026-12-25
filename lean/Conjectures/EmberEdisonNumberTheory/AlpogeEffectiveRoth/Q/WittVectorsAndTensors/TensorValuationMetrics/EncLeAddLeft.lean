module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.SubmoduleCompletion

@[expose] public section

namespace hPowIdentity_7
open Finset MulUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

structure RealDepData (W : Type) (z : ℕ) where
  s : ℕ
  A : ℕ
  S : ℕ
  enc : Fin z ↪ W
  hs : 1 ≤ s

variable {E W O : Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N : Type} {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {Γ : RealDepData W z}

def RealDepData.logHeightLeFinrank_2 (Γ : RealDepData W z) (c : ℕ) := 2 ^ c * (Γ.S + z ^ c)
def RealDepData.up (Γ : RealDepData W z) (c : ℕ) : RealDepData W z :=
  ⟨2 ^ c * Γ.s, Γ.A + c, Γ.logHeightLeFinrank_2 c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
lemma subInProof_7 (h : c ≤ c') : 2 ^ c ≤ 2 ^ c' := Nat.pow_le_pow_right two_pos h
lemma rangePolynomialIdentityLe (h : c ≤ c') : Γ.logHeightLeFinrank_2 c ≤ Γ.logHeightLeFinrank_2 c' := Nat.mul_le_mul (subInProof_7 h) (by have := powBoundInProof_46 (z := z) h; omega)
lemma powBoundInProof_65 : z ^ c ≤ Γ.logHeightLeFinrank_2 c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
lemma mulLeAdd_9 (n) : n * Γ.logHeightLeFinrank_2 c ≤ Γ.logHeightLeFinrank_2 (n + c) := by
  unfold RealDepData.logHeightLeFinrank_2; rw [pow_add 2, mul_assoc]
  have := powBoundInProof_46 (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
lemma addBound_14 {a b} (h : a ≤ Γ.logHeightLeFinrank_2 c) (h' : b ≤ Γ.logHeightLeFinrank_2 c') : a + b ≤ Γ.logHeightLeFinrank_2 (2 + (c + c')) := by
  have := rangePolynomialIdentityLe (Γ := Γ) (c.le_add_right c'); have := rangePolynomialIdentityLe (Γ := Γ) (c'.le_add_left c)
  have := mulLeAdd_9 (Γ := Γ) (c := c + c') 2; omega

variable {T T' : X → (R → O → W) → (Λ → W) → E}

variable {ν : X → (R → O → W) → N}
instance : NeZero z := ⟨by have := hz.out; omega⟩

variable {carrierInProof_31 : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']

variable {val : (carrierInProof_31 → O → W) → E} {SubmoduleParSubalgebraMatrixBindData : (carrierInProof_31 ⊕ R → O → W) → (X → Λ → W) → E}

end
end hPowIdentity_7
