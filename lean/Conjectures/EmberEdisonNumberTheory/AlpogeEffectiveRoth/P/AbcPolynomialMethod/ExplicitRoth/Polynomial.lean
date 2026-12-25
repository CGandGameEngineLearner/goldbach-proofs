import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial

def polynomialInProof_63 (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem polynomialIdentity_81 (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (polynomialInProof_63 F).eval t = optionEquivLeftEqAeval_2 F t 1 := by
  unfold polynomialInProof_63 optionEquivLeftEqAeval_2
  rw [MvPolynomial.eval_eq', Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem addEqD_2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem polynomialLeD_2 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (polynomialInProof_63 F).natDegree ≤ d := by
  unfold polynomialInProof_63
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := addEqD_2 hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem polynomialEqCoeff_5 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (polynomialInProof_63 F).coeff (m 0) = F.coeff m := by
  unfold polynomialInProof_63
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeInProof
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply hNeInProof
      have h1 := addEqD_2 hF hm
      have h2 := addEqD_2 hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem polynomialNeZero_9 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : polynomialInProof_63 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := polynomialEqCoeff_5 hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem addNeZero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousSquarefreeCondition d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ optionEquivLeftEqAeval_2 F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra hallImpl
  push_neg at hallImpl
  apply polynomialNeZero_9 hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (polynomialInProof_63 F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [polynomialIdentity_81]
    have := hallImpl ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (polynomialLeD_2 hF.1)

end ExplicitBounds.RothTheorem
