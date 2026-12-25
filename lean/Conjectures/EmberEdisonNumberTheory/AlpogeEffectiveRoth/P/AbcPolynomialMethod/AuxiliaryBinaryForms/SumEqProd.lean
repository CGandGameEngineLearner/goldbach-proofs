import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.DisjointUnion

open scoped ENNReal

namespace Arithmetic.ChartVanishingPolynomial

theorem matrixIdentityLtOne {p m : ℕ} {T : ℝ} (hp : 2 ≤ p) (hT : 0 < T) : matrixIdentity_3 p m T < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem consInProof_7 {n : ℕ} (F : (Fin (n + 1) → ℕ) → ℝ≥0∞) :
    ∑' α, F α = ∑' β : Fin n → ℕ, ∑' a : ℕ, F (Fin.cons a β) := by
  rw [← (Fin.consEquiv fun _ => ℕ).tsum_eq, ENNReal.tsum_prod']
  exact ENNReal.tsum_comm

theorem prodEqSum_8 (n : ℕ) (f : Fin n → ℕ → ℝ≥0∞) :
    ∑' a : Fin n → ℕ, ∏ v, f v (a v) = ∏ v, ∑' k, f v k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [consInProof_7]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ih (fun j => f j.succ)]

theorem sumEqProd_5 {n : ℕ} (y : ℝ≥0∞) (c : Fin n → ℕ) :
    ∑' β : Fin n → ℕ, y ^ (∑ j, c j * β j) = ∏ j, (1 - y ^ c j)⁻¹ := by
  simp_rw [← Finset.prod_pow_eq_pow_sum, pow_mul]
  rw [prodEqSum_8 n fun j k => (y ^ c j) ^ k]
  simp_rw [ENNReal.tsum_geometric]

end Arithmetic.ChartVanishingPolynomial
