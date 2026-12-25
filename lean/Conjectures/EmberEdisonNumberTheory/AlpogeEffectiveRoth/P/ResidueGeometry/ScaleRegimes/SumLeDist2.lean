import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LamSqLeSq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.LamNonneg2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DataExtIff

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.Arithmetic.ScaleRegime.logBound_40 (hA : NumberFieldAlgebraMapCondition d C) (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.existsIsUnitFactorial v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.ringHomBound (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment * (∑ v, radius (E.z v).shiftByNegFirstMoment - radius (E.ringHomBound (atTopElim (Q, 1))).shiftByNegFirstMoment)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.ScaleRegime.cLeLam (8 * C) (Arithmetic.ScaleRegime.mulLeSubring C),
    Arithmetic.ScaleRegime.cLeLam 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (logBound_79 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ logInProof_7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold logInProof_7
    positivity
  calc (k + 1) * logInProof_7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact logLePow_8 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.Arithmetic.ScaleRegime.logLeSubmodule_2 (C₁ : ℝ)
    [Arithmetic.ScaleRegime.Bd (C₁ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    EvalGtNcardCondition (s.tiImpl 1) fun p : submoduleInProof_12 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [Arithmetic.ScaleRegime.powBoundInProof_30 h₀,
    Arithmetic.ScaleRegime.cBound (2 * C₁ + 2) (Arithmetic.ScaleRegime.addLeSubring_6 C₁),
    Arithmetic.ScaleRegime.lamBound 1 2 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.ScaleRegime.lamBound_2] with s hn hC h2 ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ k Q hQ hk differentiableOnEqExp
  have hl : 0 < s.lam := by linarith
  have hJImpl : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, EvalGtNcardCondition (s.tiImpl 2) fun p : submoduleInProof_12 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine EvalGtNcardCondition.coeffBound (by omega) ?_
    have hvImpl : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamEqDivEqMulInv)
    have hv0Impl : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.tiImpl 2 * s.J ^ 9 := by
      rw [Sc.tiImpl, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJImpl (by norm_num)
    have h₃ : 0 ≤ s.tiImpl 2 := by unfold Sc.tiImpl; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.tiImpl 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (EvalGtNcardCondition.mulGt_4 one).mono ?_ fun _ h => h
  calc k * s.tiImpl 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.tiImpl; gcongr
    _ = s.tiImpl 1 := by unfold Sc.tiImpl; field_simp
include hA
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
