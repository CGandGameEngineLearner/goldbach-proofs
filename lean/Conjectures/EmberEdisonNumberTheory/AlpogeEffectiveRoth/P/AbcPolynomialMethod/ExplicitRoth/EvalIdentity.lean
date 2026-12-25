import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.LtOfLtOfLe

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial

theorem mvPolynomialInProof_591 {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ IsOpenIsConnectedCondition F) (hQ : (Q : ℝ) * Real.log (IsOpenIsConnectedCondition F) ≤ J) (j : Unit) :
    CharZeroCondition k Q J (mvPolynomialInProof_116 F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := OneLeAbsCastAbsTheory.Liouville.logBound_153 hL
      (OneLeAbsCastAbsTheory.Liouville.mvPolynomialCoeff_3 F hL a j)
    have h2 : (Q : ℝ) * intLogHeight ((mvPolynomialInProof_116 F j).coeff a) ≤ Q * Real.log (IsOpenIsConnectedCondition F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem evalEqZero_105 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (matrixInProof_65 F x y) (mvPolynomialInProof_116 F j)
    = 0 := by
  simp only [mvPolynomialInProof_116, map_sub, eval_X, eval_rename]
  have hzcImpl : (matrixInProof_65 F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [hzcImpl]
  exact sub_self _

theorem mvPolynomialInProof_524 {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hJImpl : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    CharZeroCondition k Q J (mvPolynomialInProof_170 j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → CharZeroCondition k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [OneLeAbsCastAbsTheory.Liouville.valueEqZero_125 (hc a), mul_zero]
      exact hJImpl⟩
  have hX : ∀ i : Fin 3, CharZeroCondition k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : CharZeroCondition k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem evalIdentity_219 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (matrixInProof_65 F x y) (mvPolynomialInProof_170 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [mvPolynomialInProof_170, matrixInProof_65]

theorem evalIdentity_217 (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (matrixInProof_65 F x y) (mvPolynomialInProof_170 (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [mvPolynomialInProof_170, matrixInProof_65]

end ExplicitBounds.RothTheorem
