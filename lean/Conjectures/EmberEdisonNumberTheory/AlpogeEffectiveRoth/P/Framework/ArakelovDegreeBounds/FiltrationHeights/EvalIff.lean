module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.GenEqAlgebraMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {y z : A.M.F} {R₀ R₁ e : ℕ}

def evalDistinctElim (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def evalIff (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem castAbsCastOne {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : StepLogCondition_2 (evalDistinctElim x R₀ e j) 1 := fun k i => by
  rw [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_le, evalDistinctElim, of_apply]
  split_ifs
  · have h₁ : (i.1.choose j : ℚ) ≤ 2 ^ e := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le)
    have hx₀ : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx)
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ h₁ (by positivity))).trans
      (pow_le_one₀ hx₀ (inv_le_one_of_one_le₀ hx))
  · simp

theorem iteEqRightLeTotalLe (hy : BinaryForms.IsIntegerStepWithin y R₀) (x : ℚ) (j : ℕ) : (aevalEqZero_4 y R₀ e).map (evalDistinctElim x R₀ e j) ≤ subInProof_37 y R₀ := by
  refine truncLe fun k i h => ?_
  have hk : k.1 = 2 * R₀ - i.1 := by_contra fun hk => h (ite_eq_right hk)
  rcases le_total i.1 (2 * R₀) with hi | hi
  · refine y.anti (le_of_eq ?_)
    rw [hk, Nat.cast_sub hi]
    push_cast
    ring
  · rw [hk, Nat.sub_eq_zero_of_le hi, Nat.cast_zero, zero_sub, hy.2.1]
    exact le_top

theorem aevalIdentityEqEvalIff {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    aevalIdentity_10 a c q e j i = evalIff c (c / a) R₀ e j * (matrixInProof_110 (c / a) R₀ * evalDistinctElim (c / a) R₀ e j) () i := by
  have hx : c / a ≠ 0 := div_ne_zero hc ha
  rw [aevalIdentityEqPow h, Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩
    (fun k _ hk => by rw [evalDistinctElim, of_apply, ite_eq_right fun e => hk (Fin.ext e), mul_zero]) (by simp),
    evalDistinctElim, of_apply, ite_eq_left rfl, matrixInProof_110, evalIff]
  rcases lt_or_ge i.1 j.1 with hij | hij
  · simp [Nat.choose_eq_zero_of_lt hij]
  have e₁ : a ^ (i.1 - j.1) = c ^ ((i : ℤ) - j) * (c / a) ^ ((j : ℤ) - i) := by
    rw [← neg_sub (i : ℤ), _root_.zpow_neg, ← _root_.inv_zpow, ← mul_zpow, inv_div, mul_div_cancel₀ _ hc,
      ← Nat.cast_sub hij, zpow_natCast]
  have e₂ : c ^ ((e : ℤ) - 1 - j) = c ^ ((i : ℤ) - j) * c ^ (e - 1 - i.1) := by
    rw [← zpow_natCast, ← zpow_add₀ hc]
    congr 1
    omega
  have e₃ : (c / a) ^ ((j : ℤ) - i) = (c / a) ^ ((j : ℤ) - R₀) * (c / a) ^ (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀) *
      (c / a)⁻¹ ^ (i.1 - 2 * R₀) := by
    rw [inv_pow, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hx, ← zpow_add₀ hx]
    congr 1
    omega
  rw [e₁, e₂, e₃]
  field_simp

theorem logIdentity_131 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (evalIff c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [evalIff]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_zpow, Real.log_zpow]
  push_cast
  rfl

variable (d : ArakelovDegree A) {Γ : A.M.Sub (Fin e)}

theorem supportMonomialPos {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.IsStepGenerated Γ) (xEqZero : A.IsFiniteStepGenerated y)
    (hy : BinaryForms.IsIntegerStepWithin y R₀) (subringInProof_8 : A.IsFiniteStepGenerated z) (le : Γ ≤ aevalEqZero_4 y R₀ e)
    (top : Γ.map (aevalIdentity_10 (a : ℚ) c (2 * R₁) e) ⊔ BinaryForms.mulEqPrime z R₁ = ⊤) {m : ℝ}
    (sectionsInProof_2 : d.rationalMapDegreeDefect (subInProof_37 y R₀) (matrixInProof_110 (c / a) R₀) ≤ y.firstMoment * Real.log (c / a) + m) : ∃ q : ℚ, 0 < q ∧
    d.rationalMapDegreeDefect (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) (fromCols (aevalIdentity_10 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        FiniteMassSubmoduleSystem.rank (BinaryForms.mulEqPrime z R₁) * Real.log q ≤
      ∑ j, subInProof_50 z R₁ j * (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.firstMoment) * Real.log (c / a)) -
        d.logBound_16 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * lamBinEntropy (4 * R₀ + 3)) +
        3 * lamBinEntropy ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have pos : ∀ j : Fin (2 * R₁), 0 < evalIff c (c / a) R₀ e j := fun j => by rw [evalIff]; positivity
  have gEqInl := subEqTop_13 hy (x := c / a) (by positivity)
  obtain ⟨q, hq, hn⟩ := genEqAlgebraMap (matrixInProof_110 (c / a) R₀) pos
  refine ⟨q, hq, ?_⟩
  have mon := fromColsBound_2 d hΓ (rootSub xEqZero R₀) gEqInl (U := fun j : Fin (2 * R₁) => z.step (R₁ - j))
    (fun j => subringInProof_8.2 _) (q := q) (fun j => (pos j).ne') (fun j => castAbsCastOne hx j)
    (fun j => (monoIdentity _ le).trans (iteEqRightLeTotalLe hy _ j))
    (aevalIdentityEqEvalIff (by positivity) (by positivity) he)
    (by rw [directSumSubmodulesIdentity, smulMemMapSmulEq hq.ne'.isUnit, SubmoduleSystem.Sub.matrixEqS]; exact top)
  have mvPolynomialIffEval := Finset.sum_le_sum fun (j : Fin (2 * R₁)) (_ : j ∈ Finset.univ) =>
    fromColsLeLog d (rootSub xEqZero R₀) gEqInl (subringInProof_8.2 (R₁ - j)) (pos j) hq (hn j)
  have b : d.logBound_16 z y R₁ R₀ (c / a) = ∑ j : Fin (2 * R₁), (d.supportGtLog (subInProof_37 y R₀) (matrixInProof_110 (c / a) R₀)
      (z.step (R₁ - j)) - (1 - subInProof_50 z R₁ j) * (y.firstMoment * Real.log (c / a))) := by
    rw [ArakelovDegree.logBound_16, iocEqRange R₁ fun i => d.supportGtLog (subInProof_37 y R₀) (matrixInProof_110 (c / a) R₀) (z.step i) -
      FiniteMassSubmoduleSystem.rank (z.step i) * (y.firstMoment * Real.log |((c / a : ℚ) : ℝ)|), abs_of_pos (by positivity)]
    simp only [subInProof_50, sub_sub_cancel, Rat.cast_div, Rat.cast_natCast]
  simp only [Fintype.card_fin] at mon mvPolynomialIffEval
  rw [show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring] at mvPolynomialIffEval
  have count : 2 * R₁ * (m + 3 * lamBinEntropy (4 * R₀ + 3)) = ∑ _j : Fin (2 * R₁), (m + 3 * lamBinEntropy (4 * R₀ + 3)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]
  rw [BinaryForms.mulEqPrime, BinaryForms.sumIdentity_7, Finset.sum_mul, b, count, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    sub_le_iff_le_add, add_right_comm, ← Finset.sum_add_distrib]
  refine mon.trans (add_le_add (mvPolynomialIffEval.trans (Finset.sum_le_sum fun j _ => ?_)) le_rfl)
  rw [logIdentity_131 ha hc, subInProof_50]
  linarith

end FromColsSubTheory
end ArithmeticProofFramework
