module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.AddCommMonoidEquivFinOfCardEq
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def mvPolynomialPolynomial_3 (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma matrixIdentity_633 (x x' y : zMod n) : matrixInProof_191 K n (x + x') y = matrixInProof_191 K n x y * matrixInProof_191 K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [matrixInProof_191, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma matrixIdentity_158 (x y : zMod n) : matrixInProof_191 K n x y = matrixInProof_191 K n y x := by simp only [matrixInProof_191, mul_comm]
lemma matrixIdentity_206 (x y y' : zMod n) : matrixInProof_191 K n x (y + y') = matrixInProof_191 K n x y * matrixInProof_191 K n x y' := by
  simp only [matrixIdentity_158 x, matrixIdentity_633]
lemma matrixIdentity_678 (x y : zMod n) : ∃ b, matrixInProof_191 K n x y = mvPolynomialPolynomial_3 K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma matrixEqOne_40 (x y : zMod n) : matrixInProof_191 K n x y * matrixInProof_191 K n x y = 1 := by
  obtain ⟨b, h⟩ := matrixIdentity_678 (K := K) x y; cases b <;> simp [h, mvPolynomialPolynomial_3]
lemma matrixIdentity_383 (h2 : (2:K) ≠ 0) (x y : zMod n) :
    ∑ t, (2 ^ n)⁻¹ * matrixInProof_191 K n x t * matrixInProof_191 K n t y = adjoinEqTop (x = y) := by
  simp only [mul_assoc, ← mul_sum, matrixIdentity_158 _ y]
  by_cases h : x = y
  · simp [h, matrixEqOne_40, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : matrixInProof_191 K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [matrixInProof_191, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => matrixInProof_191 K n (x + y) t
  simp only [Equiv.coe_addRight, matrixIdentity_206, e, ← sum_mul] at this
  simp only [← matrixIdentity_633, h, valueEqZero_75]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, matrixInProof_191 K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end MulUnusedSectionVarsTheory
