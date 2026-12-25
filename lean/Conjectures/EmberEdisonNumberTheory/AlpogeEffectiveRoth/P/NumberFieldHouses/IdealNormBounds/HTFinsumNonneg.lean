import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

section

noncomputable section
namespace Arithmetic
open modularFormCard

def BlockSizeCardCondition (blockSizeImpl : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ blockSizeImpl k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion (ι × Fin d) (κ × Fin d) Unit n s (blockSizeImpl k) J₀ Q →
    NumberFieldFinrankCondition_11 d ι κ n s k J₀ ((Q + 1) * blockSizeImpl k)

theorem cardLeAdd_4 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (LtImpl r) ≤ powEqMul d r s l m κ ∧ 7 ≤ powEqMul d r s l m κ ∧ d + 1 ≤ powEqMul d r s l m κ ∧ m + 1 ≤ powEqMul d r s l m κ := by
  have h1 : m + 1 ≤ submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1) := by
    have : m + 1 ≤ submoduleInProof_26 m := by unfold submoduleInProof_26; nlinarith
    nlinarith [Nat.zero_le (subgroupEquiv d κ (d + 1)), Nat.zero_le (submoduleInProof_26 m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (LtImpl r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [powEqMul, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have h6Impl : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have h8Impl : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h9Impl : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem unfoldLe (d t : ℕ) : 2 ≤ lamIdentityMatrix d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold lamIdentityMatrix
  nlinarith

theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem mvPolynomialEqZero_2 (ε A : ℝ) : AbcStatement.RelativeInequalityAt 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end Arithmetic
